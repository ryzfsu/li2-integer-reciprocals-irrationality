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

def q11EdgeS005G028082F02U : Rat := ((41059978136155213837589 : Rat) / 16113808892737770805000)
def q11EdgeS005G028082F02LogArgument : Rat := ((1783355929809551867899767706243587104469332921 : Rat) / 259654837031674863180278301880710348025000000)
def q11EdgeS005G028082F02AtanArgument : Rat := ((41059978136155213837589 : Rat) / 9870872568725000000000)
theorem q11EdgeS005G028082F02U_exact : q11EdgeS005G028082X + frequencyEdge 2 = q11EdgeS005G028082F02U := by
  have hBridge1 : q11EdgeS005G028082X = N3.frac (775455904310786825089) (16113808892737770805000) := by simp only [q11EdgeS005G028082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((775455904310786825089 : Int) * 2 + (5 : Int) * 16113808892737770805000) * (16113808892737770805000 : Int) = (41059978136155213837589 : Int) * 16113808892737770805000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G028082X + frequencyEdge 2) = N3.frac (41059978136155213837589) (16113808892737770805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G028082F02U = N3.frac (41059978136155213837589) (16113808892737770805000) := by simp only [q11EdgeS005G028082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (41059978136155213837589 : Int) * 16113808892737770805000 = (41059978136155213837589 : Int) * 16113808892737770805000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G028082X + frequencyEdge 2) = q11EdgeS005G028082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G028082F02LogArgument_exact : q11EdgeS005G028082F02U ^ 2 + q11EdgeS005G028082Y ^ 2 = q11EdgeS005G028082F02LogArgument := by
  have hBridge1 : q11EdgeS005G028082F02U = N3.frac (41059978136155213837589) (16113808892737770805000) := by simp only [q11EdgeS005G028082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (41059978136155213837589 : Int) * (41059978136155213837589 : Int) * (259654837031674863180278301880710348025000000 : Int) = (1685921804541544188051642081243587104469332921 : Int) * 16113808892737770805000 * 16113808892737770805000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F02U * q11EdgeS005G028082F02U) = N3.frac (1685921804541544188051642081243587104469332921) (259654837031674863180278301880710348025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F02U ^ 2) = (q11EdgeS005G028082F02U * q11EdgeS005G028082F02U) := pow_two q11EdgeS005G028082F02U
  have hBridge8 : (q11EdgeS005G028082F02U ^ 2) = N3.frac (1685921804541544188051642081243587104469332921) (259654837031674863180278301880710348025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1685921804541544188051642081243587104469332921 : Int) * 10386193481266994527211132075228413921 + (3897365010720307193925025000000000000 : Int) * 259654837031674863180278301880710348025000000) * (259654837031674863180278301880710348025000000 : Int) = (1783355929809551867899767706243587104469332921 : Int) * 259654837031674863180278301880710348025000000 * 10386193481266994527211132075228413921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G028082F02U ^ 2) + (q11EdgeS005G028082Y ^ 2)) = N3.frac (1783355929809551867899767706243587104469332921) (259654837031674863180278301880710348025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G028082F02LogArgument = N3.frac (1783355929809551867899767706243587104469332921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1783355929809551867899767706243587104469332921 : Int) * 259654837031674863180278301880710348025000000 = (1783355929809551867899767706243587104469332921 : Int) * 259654837031674863180278301880710348025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G028082F02U ^ 2) + (q11EdgeS005G028082Y ^ 2)) = q11EdgeS005G028082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G028082F02AtanArgument_exact : q11EdgeS005G028082F02U / q11EdgeS005G028082Y = q11EdgeS005G028082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G028082F02U = N3.frac (41059978136155213837589) (16113808892737770805000) := by simp only [q11EdgeS005G028082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082Y = N3.frac (1974174513745000000) (3222761778547554161) := by simp only [q11EdgeS005G028082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1974174513745000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (41059978136155213837589 : Int) * 3222761778547554161 * (9870872568725000000000 : Int) = (41059978136155213837589 : Int) * 16113808892737770805000 * (1974174513745000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F02U / q11EdgeS005G028082Y) = N3.frac (41059978136155213837589) (9870872568725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G028082F02AtanArgument = N3.frac (41059978136155213837589) (9870872568725000000000) := by simp only [q11EdgeS005G028082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (41059978136155213837589 : Int) * 9870872568725000000000 = (41059978136155213837589 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G028082F02U / q11EdgeS005G028082Y) = q11EdgeS005G028082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G028082F02LogK : Int := 3
def q11EdgeS005G028082F02LogDown : Rat := ((943955350353 : Rat) / 1099511627776)
def q11EdgeS005G028082F02LogUp : Rat := ((471977675177 : Rat) / 549755813888)
def q11EdgeS005G028082F02LogY : Rat := ((-155556277423 : Rat) / 2043466978129)
theorem q11EdgeS005G028082F02LogK_exact : logRed q11EdgeS005G028082F02LogArgument = q11EdgeS005G028082F02LogK := by
  have hBridge1 : q11EdgeS005G028082F02LogArgument = N3.frac (1783355929809551867899767706243587104469332921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (259654837031674863180278301880710348025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-29849477243822715860658383119124664458934519 : Int) * 1783355929809551867899767706243587104469332921 + (205011556314634747269945058409046308201888254 : Int) * 259654837031674863180278301880710348025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G028082F02LogArgument.num = (1783355929809551867899767706243587104469332921 : Int) ∧ q11EdgeS005G028082F02LogArgument.den = (259654837031674863180278301880710348025000000 : Nat) := N3.canonical hInt2 (-29849477243822715860658383119124664458934519) (205011556314634747269945058409046308201888254) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 1783355929809551867899767706243587104469332921 := by decide +kernel
  have hInt6 : (1783355929809551867899767706243587104469332921 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1783355929809551867899767706243587104469332921 = 150 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 147 ≤ 259654837031674863180278301880710348025000000 := by decide +kernel
  have hInt9 : (259654837031674863180278301880710348025000000 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 259654837031674863180278301880710348025000000 = 147 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2077238696253398905442226415045682784200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1783355929809551867899767706243587104469332921 : Int) * 1 * (2077238696253398905442226415045682784200000000 : Int) = (1783355929809551867899767706243587104469332921 : Int) * 259654837031674863180278301880710348025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082F02LogArgument / pow2z (3 : Int)) = N3.frac (1783355929809551867899767706243587104469332921) (2077238696253398905442226415045682784200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2077238696253398905442226415045682784200000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1783355929809551867899767706243587104469332921 : Int) * 3 ≤ (4 : Int) * 2077238696253398905442226415045682784200000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G028082F02LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (2077238696253398905442226415045682784200000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 2077238696253398905442226415045682784200000000 ≤ (1783355929809551867899767706243587104469332921 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G028082F02LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 147 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G028082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G028082F02LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1783355929809551867899767706243587104469332921 : Int) - (Nat.log2 259654837031674863180278301880710348025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G028082F02LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS005G028082F02LogDown_exact : rdn (q11EdgeS005G028082F02LogArgument / pow2z q11EdgeS005G028082F02LogK) = q11EdgeS005G028082F02LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G028082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G028082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G028082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F02LogArgument = N3.frac (1783355929809551867899767706243587104469332921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2077238696253398905442226415045682784200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1783355929809551867899767706243587104469332921 : Int) * 1 * (2077238696253398905442226415045682784200000000 : Int) = (1783355929809551867899767706243587104469332921 : Int) * 259654837031674863180278301880710348025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F02LogArgument / pow2z q11EdgeS005G028082F02LogK) = N3.frac (1783355929809551867899767706243587104469332921) (2077238696253398905442226415045682784200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2077238696253398905442226415045682784200000000 : Nat) := by decide +kernel
  have hInt17 : (943955350353 : Int) * 2077238696253398905442226415045682784200000000 ≤ (1783355929809551867899767706243587104469332921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1783355929809551867899767706243587104469332921 : Int) * 1099511627776 < ((943955350353 : Int)+1) * 2077238696253398905442226415045682784200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G028082F02LogArgument / pow2z q11EdgeS005G028082F02LogK)) = N3.frac (943955350353) 1099511627776 := root129_rdn_cert (943955350353 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G028082F02LogDown = N3.frac (943955350353) (1099511627776) := by simp only [q11EdgeS005G028082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (943955350353 : Int) * 1099511627776 = (943955350353 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G028082F02LogArgument / pow2z q11EdgeS005G028082F02LogK)) = q11EdgeS005G028082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G028082F02LogUp_exact : rup (q11EdgeS005G028082F02LogArgument / pow2z q11EdgeS005G028082F02LogK) = q11EdgeS005G028082F02LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G028082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G028082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G028082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F02LogArgument = N3.frac (1783355929809551867899767706243587104469332921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2077238696253398905442226415045682784200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1783355929809551867899767706243587104469332921 : Int) * 1 * (2077238696253398905442226415045682784200000000 : Int) = (1783355929809551867899767706243587104469332921 : Int) * 259654837031674863180278301880710348025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F02LogArgument / pow2z q11EdgeS005G028082F02LogK) = N3.frac (1783355929809551867899767706243587104469332921) (2077238696253398905442226415045682784200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2077238696253398905442226415045682784200000000 : Nat) := by decide +kernel
  have hInt17 : ((943955350354 : Int)-1) * 2077238696253398905442226415045682784200000000 < (1783355929809551867899767706243587104469332921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1783355929809551867899767706243587104469332921 : Int) * 1099511627776 ≤ (943955350354 : Int) * 2077238696253398905442226415045682784200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G028082F02LogArgument / pow2z q11EdgeS005G028082F02LogK)) = N3.frac (943955350354) 1099511627776 := root129_rup_cert (943955350354 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G028082F02LogUp = N3.frac (471977675177) (549755813888) := by simp only [q11EdgeS005G028082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (943955350354 : Int) * 549755813888 = (471977675177 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G028082F02LogArgument / pow2z q11EdgeS005G028082F02LogK)) = q11EdgeS005G028082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G028082F02LogY_exact : logCoordinate q11EdgeS005G028082F02LogDown = q11EdgeS005G028082F02LogY := by
  have hBridge1 : q11EdgeS005G028082F02LogDown = N3.frac (943955350353) (1099511627776) := by simp only [q11EdgeS005G028082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((943955350353 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-155556277423 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G028082F02LogDown - (1 : Rat)) = N3.frac (-155556277423) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((943955350353 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2043466978129 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G028082F02LogDown + (1 : Rat)) = N3.frac (2043466978129) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2043466978129 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2043466978129 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-155556277423 : Int) * 1099511627776 * (2043466978129 : Int) = (-155556277423 : Int) * 1099511627776 * (2043466978129 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G028082F02LogDown - (1 : Rat)) / (q11EdgeS005G028082F02LogDown + (1 : Rat))) = N3.frac (-155556277423) (2043466978129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G028082F02LogDown = ((q11EdgeS005G028082F02LogDown - (1 : Rat)) / (q11EdgeS005G028082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G028082F02LogDown = N3.frac (-155556277423) (2043466978129) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G028082F02LogY = N3.frac (-155556277423) (2043466978129) := by simp only [q11EdgeS005G028082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2043466978129 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2043466978129 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-155556277423 : Int) * 2043466978129 = (-155556277423 : Int) * 2043466978129 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G028082F02LogDown = q11EdgeS005G028082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G028082F02LogH0 : Rat := ((4407785776145859795794469455886692714388252688001157262696885590730339824744630703843199813099374894250104482470713153234652908 : Rat) / 4399258473207296622486705942537457884911625655216690759934042227335301976910147659566074956149343335508976999080095777851831465)
def q11EdgeS005G028082F02LogH1 : Rat := ((352400575239222187169688260353217762742813421900869401587167602370985479475827794341925357974543744867 : Rat) / 1053523508897703902019448632666592612647122075806824872081812879525115243732901735092009905481455097865)
def q11EdgeS005G028082F02LogH2 : Rat := ((50668843069851532438862524241714719422372198246833580398920053043190972300128 : Rat) / 252295197147383081387143080576518615687416556172955112826942303742608491708265)
def q11EdgeS005G028082F02LogH3 : Rat := ((1734075219048361483405321551060305501720784440961455 : Rat) / 12083805622949326505766692962161855982349931813580533)
def q11EdgeS005G028082F02LogH4 : Rat := ((46151109996751648663435412 : Rat) / 413399971779663029469723459)
def q11EdgeS005G028082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G028082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G028082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G028082F02LogP1 : Rat := ((24197755445701339520929 : Rat) / 4175757290703666964340641)
def q11EdgeS005G028082F02LogP2 : Rat := ((585531368609968832448198679540426919229023041 : Rat) / 17436948950864829012650350594750152932683884290881)
def q11EdgeS005G028082F02LogP3 : Rat := ((14168544863410831686203509527894016714516560901808426642607642725089 : Rat) / 72812466709201466489795982850366122853511271622786468348323897184013994721)
def q11EdgeS005G028082F02LogP4 : Rat := ((342846983626263194173575100492418244967705798749253529520753129900898671907732911308887681 : Rat) / 304047188715066061188874064261642889652849083926933585016396213427161686503001943749497808219756161)
def q11EdgeS005G028082F02LogP5 : Rat := ((8296127465084688191065115298840996233435202484765173533617289047350710507636586172032680710319034777532409775649 : Rat) / 1269627264994890800140463475479785825371320535416072369389333976142944293480562095112864345209045695673586435520951162439201)
def q11EdgeS005G028082F02LogP6 : Rat := ((200747663546485463123401508462417470378764454947706545782086963818800217587682583229589116117995317742686003590306088523629586030057921 : Rat) / 5301655308278571834843538767734947212327355636550548396812478318600731196521062797947117471844809781430538371999981801184023377373445727180215867841)
theorem q11EdgeS005G028082F02LogH6_exact : hsum (q11EdgeS005G028082F02LogY ^ 2) 6 0 = q11EdgeS005G028082F02LogH6 := by
  have hBridge1 : q11EdgeS005G028082F02LogY = N3.frac (-155556277423) (2043466978129) := by simp only [q11EdgeS005G028082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2043466978129 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2043466978129 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4175757290703666964340641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-155556277423 : Int) * (-155556277423 : Int) * (4175757290703666964340641 : Int) = (24197755445701339520929 : Int) * 2043466978129 * 2043466978129 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogY) = N3.frac (24197755445701339520929) (4175757290703666964340641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F02LogY ^ 2) = (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogY) := pow_two q11EdgeS005G028082F02LogY
  have hBridge8 : (q11EdgeS005G028082F02LogY ^ 2) = N3.frac (24197755445701339520929) (4175757290703666964340641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G028082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G028082F02LogH5_exact : hsum (q11EdgeS005G028082F02LogY ^ 2) 5 1 = q11EdgeS005G028082F02LogH5 := by
  have hBridge1 : q11EdgeS005G028082F02LogY = N3.frac (-155556277423) (2043466978129) := by simp only [q11EdgeS005G028082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2043466978129 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2043466978129 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4175757290703666964340641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-155556277423 : Int) * (-155556277423 : Int) * (4175757290703666964340641 : Int) = (24197755445701339520929 : Int) * 2043466978129 * 2043466978129 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogY) = N3.frac (24197755445701339520929) (4175757290703666964340641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F02LogY ^ 2) = (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogY) := pow_two q11EdgeS005G028082F02LogY
  have hBridge8 : (q11EdgeS005G028082F02LogY ^ 2) = N3.frac (24197755445701339520929) (4175757290703666964340641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4175757290703666964340641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (24197755445701339520929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4175757290703666964340641 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082F02LogY ^ 2) * q11EdgeS005G028082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G028082F02LogY ^ 2) * q11EdgeS005G028082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G028082F02LogY ^ 2) * q11EdgeS005G028082F02LogH6)) = q11EdgeS005G028082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082F02LogY ^ 2) 5 0 q11EdgeS005G028082F02LogH6 q11EdgeS005G028082F02LogH5 q11EdgeS005G028082F02LogH6_exact hBridge32
theorem q11EdgeS005G028082F02LogH4_exact : hsum (q11EdgeS005G028082F02LogY ^ 2) 4 2 = q11EdgeS005G028082F02LogH4 := by
  have hBridge1 : q11EdgeS005G028082F02LogY = N3.frac (-155556277423) (2043466978129) := by simp only [q11EdgeS005G028082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2043466978129 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2043466978129 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4175757290703666964340641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-155556277423 : Int) * (-155556277423 : Int) * (4175757290703666964340641 : Int) = (24197755445701339520929 : Int) * 2043466978129 * 2043466978129 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogY) = N3.frac (24197755445701339520929) (4175757290703666964340641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F02LogY ^ 2) = (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogY) := pow_two q11EdgeS005G028082F02LogY
  have hBridge8 : (q11EdgeS005G028082F02LogY ^ 2) = N3.frac (24197755445701339520929) (4175757290703666964340641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F02LogH4 = N3.frac (46151109996751648663435412) (413399971779663029469723459) := by simp only [q11EdgeS005G028082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4175757290703666964340641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (45933330197740336607747051 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (24197755445701339520929 : Int) * (1 : Int) * (45933330197740336607747051 : Int) = (24197755445701339520929 : Int) * 4175757290703666964340641 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082F02LogY ^ 2) * q11EdgeS005G028082F02LogH5) = N3.frac (24197755445701339520929) (45933330197740336607747051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (45933330197740336607747051 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (413399971779663029469723459 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 45933330197740336607747051 + (24197755445701339520929 : Int) * 9) * (413399971779663029469723459 : Int) = (46151109996751648663435412 : Int) * 9 * 45933330197740336607747051 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G028082F02LogY ^ 2) * q11EdgeS005G028082F02LogH5)) = N3.frac (46151109996751648663435412) (413399971779663029469723459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (413399971779663029469723459 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (413399971779663029469723459 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (46151109996751648663435412 : Int) * 413399971779663029469723459 = (46151109996751648663435412 : Int) * 413399971779663029469723459 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G028082F02LogY ^ 2) * q11EdgeS005G028082F02LogH5)) = q11EdgeS005G028082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082F02LogY ^ 2) 4 1 q11EdgeS005G028082F02LogH5 q11EdgeS005G028082F02LogH4 q11EdgeS005G028082F02LogH5_exact hBridge32
theorem q11EdgeS005G028082F02LogH3_exact : hsum (q11EdgeS005G028082F02LogY ^ 2) 3 3 = q11EdgeS005G028082F02LogH3 := by
  have hBridge1 : q11EdgeS005G028082F02LogY = N3.frac (-155556277423) (2043466978129) := by simp only [q11EdgeS005G028082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2043466978129 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2043466978129 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4175757290703666964340641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-155556277423 : Int) * (-155556277423 : Int) * (4175757290703666964340641 : Int) = (24197755445701339520929 : Int) * 2043466978129 * 2043466978129 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogY) = N3.frac (24197755445701339520929) (4175757290703666964340641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F02LogY ^ 2) = (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogY) := pow_two q11EdgeS005G028082F02LogY
  have hBridge8 : (q11EdgeS005G028082F02LogY ^ 2) = N3.frac (24197755445701339520929) (4175757290703666964340641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F02LogH3 = N3.frac (1734075219048361483405321551060305501720784440961455) (12083805622949326505766692962161855982349931813580533) := by simp only [q11EdgeS005G028082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082F02LogH4 = N3.frac (46151109996751648663435412) (413399971779663029469723459) := by simp only [q11EdgeS005G028082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4175757290703666964340641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (413399971779663029469723459 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1726257946135618072252384708880265140335704544797219 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (24197755445701339520929 : Int) * (46151109996751648663435412 : Int) * (1726257946135618072252384708880265140335704544797219 : Int) = (1116753273249058736133834597148623055011413737748 : Int) * 4175757290703666964340641 * 413399971779663029469723459 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082F02LogY ^ 2) * q11EdgeS005G028082F02LogH4) = N3.frac (1116753273249058736133834597148623055011413737748) (1726257946135618072252384708880265140335704544797219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1726257946135618072252384708880265140335704544797219 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (12083805622949326505766692962161855982349931813580533 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1726257946135618072252384708880265140335704544797219 + (1116753273249058736133834597148623055011413737748 : Int) * 7) * (12083805622949326505766692962161855982349931813580533 : Int) = (1734075219048361483405321551060305501720784440961455 : Int) * 7 * 1726257946135618072252384708880265140335704544797219 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G028082F02LogY ^ 2) * q11EdgeS005G028082F02LogH4)) = N3.frac (1734075219048361483405321551060305501720784440961455) (12083805622949326505766692962161855982349931813580533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12083805622949326505766692962161855982349931813580533 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12083805622949326505766692962161855982349931813580533 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1734075219048361483405321551060305501720784440961455 : Int) * 12083805622949326505766692962161855982349931813580533 = (1734075219048361483405321551060305501720784440961455 : Int) * 12083805622949326505766692962161855982349931813580533 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G028082F02LogY ^ 2) * q11EdgeS005G028082F02LogH4)) = q11EdgeS005G028082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082F02LogY ^ 2) 3 2 q11EdgeS005G028082F02LogH4 q11EdgeS005G028082F02LogH3 q11EdgeS005G028082F02LogH4_exact hBridge32
theorem q11EdgeS005G028082F02LogH2_exact : hsum (q11EdgeS005G028082F02LogY ^ 2) 2 4 = q11EdgeS005G028082F02LogH2 := by
  have hBridge1 : q11EdgeS005G028082F02LogY = N3.frac (-155556277423) (2043466978129) := by simp only [q11EdgeS005G028082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2043466978129 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2043466978129 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4175757290703666964340641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-155556277423 : Int) * (-155556277423 : Int) * (4175757290703666964340641 : Int) = (24197755445701339520929 : Int) * 2043466978129 * 2043466978129 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogY) = N3.frac (24197755445701339520929) (4175757290703666964340641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F02LogY ^ 2) = (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogY) := pow_two q11EdgeS005G028082F02LogY
  have hBridge8 : (q11EdgeS005G028082F02LogY ^ 2) = N3.frac (24197755445701339520929) (4175757290703666964340641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F02LogH2 = N3.frac (50668843069851532438862524241714719422372198246833580398920053043190972300128) (252295197147383081387143080576518615687416556172955112826942303742608491708265) := by simp only [q11EdgeS005G028082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082F02LogH3 = N3.frac (1734075219048361483405321551060305501720784440961455) (12083805622949326505766692962161855982349931813580533) := by simp only [q11EdgeS005G028082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4175757290703666964340641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12083805622949326505766692962161855982349931813580533 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (50459039429476616277428616115303723137483311234591022565388460748521698341653 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (24197755445701339520929 : Int) * (1734075219048361483405321551060305501720784440961455 : Int) * (50459039429476616277428616115303723137483311234591022565388460748521698341653 : Int) = (41960728074983232286781625282199256977777402448511566706318458933854791695 : Int) * 4175757290703666964340641 * 12083805622949326505766692962161855982349931813580533 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082F02LogY ^ 2) * q11EdgeS005G028082F02LogH3) = N3.frac (41960728074983232286781625282199256977777402448511566706318458933854791695) (50459039429476616277428616115303723137483311234591022565388460748521698341653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (50459039429476616277428616115303723137483311234591022565388460748521698341653 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (252295197147383081387143080576518615687416556172955112826942303742608491708265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 50459039429476616277428616115303723137483311234591022565388460748521698341653 + (41960728074983232286781625282199256977777402448511566706318458933854791695 : Int) * 5) * (252295197147383081387143080576518615687416556172955112826942303742608491708265 : Int) = (50668843069851532438862524241714719422372198246833580398920053043190972300128 : Int) * 5 * 50459039429476616277428616115303723137483311234591022565388460748521698341653 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G028082F02LogY ^ 2) * q11EdgeS005G028082F02LogH3)) = N3.frac (50668843069851532438862524241714719422372198246833580398920053043190972300128) (252295197147383081387143080576518615687416556172955112826942303742608491708265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (252295197147383081387143080576518615687416556172955112826942303742608491708265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (252295197147383081387143080576518615687416556172955112826942303742608491708265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (50668843069851532438862524241714719422372198246833580398920053043190972300128 : Int) * 252295197147383081387143080576518615687416556172955112826942303742608491708265 = (50668843069851532438862524241714719422372198246833580398920053043190972300128 : Int) * 252295197147383081387143080576518615687416556172955112826942303742608491708265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G028082F02LogY ^ 2) * q11EdgeS005G028082F02LogH3)) = q11EdgeS005G028082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082F02LogY ^ 2) 2 3 q11EdgeS005G028082F02LogH3 q11EdgeS005G028082F02LogH2 q11EdgeS005G028082F02LogH3_exact hBridge32
theorem q11EdgeS005G028082F02LogH1_exact : hsum (q11EdgeS005G028082F02LogY ^ 2) 1 5 = q11EdgeS005G028082F02LogH1 := by
  have hBridge1 : q11EdgeS005G028082F02LogY = N3.frac (-155556277423) (2043466978129) := by simp only [q11EdgeS005G028082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2043466978129 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2043466978129 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4175757290703666964340641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-155556277423 : Int) * (-155556277423 : Int) * (4175757290703666964340641 : Int) = (24197755445701339520929 : Int) * 2043466978129 * 2043466978129 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogY) = N3.frac (24197755445701339520929) (4175757290703666964340641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F02LogY ^ 2) = (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogY) := pow_two q11EdgeS005G028082F02LogY
  have hBridge8 : (q11EdgeS005G028082F02LogY ^ 2) = N3.frac (24197755445701339520929) (4175757290703666964340641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F02LogH1 = N3.frac (352400575239222187169688260353217762742813421900869401587167602370985479475827794341925357974543744867) (1053523508897703902019448632666592612647122075806824872081812879525115243732901735092009905481455097865) := by simp only [q11EdgeS005G028082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082F02LogH2 = N3.frac (50668843069851532438862524241714719422372198246833580398920053043190972300128) (252295197147383081387143080576518615687416556172955112826942303742608491708265) := by simp only [q11EdgeS005G028082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4175757290703666964340641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (252295197147383081387143080576518615687416556172955112826942303742608491708265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1053523508897703902019448632666592612647122075806824872081812879525115243732901735092009905481455097865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (24197755445701339520929 : Int) * (50668843069851532438862524241714719422372198246833580398920053043190972300128 : Int) * (1053523508897703902019448632666592612647122075806824872081812879525115243732901735092009905481455097865 : Int) = (1226072273320886496538716131020225193772729965261110893229975862613731564860549311255389480725378912 : Int) * 4175757290703666964340641 * 252295197147383081387143080576518615687416556172955112826942303742608491708265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082F02LogY ^ 2) * q11EdgeS005G028082F02LogH2) = N3.frac (1226072273320886496538716131020225193772729965261110893229975862613731564860549311255389480725378912) (1053523508897703902019448632666592612647122075806824872081812879525115243732901735092009905481455097865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1053523508897703902019448632666592612647122075806824872081812879525115243732901735092009905481455097865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1053523508897703902019448632666592612647122075806824872081812879525115243732901735092009905481455097865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1053523508897703902019448632666592612647122075806824872081812879525115243732901735092009905481455097865 + (1226072273320886496538716131020225193772729965261110893229975862613731564860549311255389480725378912 : Int) * 3) * (1053523508897703902019448632666592612647122075806824872081812879525115243732901735092009905481455097865 : Int) = (352400575239222187169688260353217762742813421900869401587167602370985479475827794341925357974543744867 : Int) * 3 * 1053523508897703902019448632666592612647122075806824872081812879525115243732901735092009905481455097865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G028082F02LogY ^ 2) * q11EdgeS005G028082F02LogH2)) = N3.frac (352400575239222187169688260353217762742813421900869401587167602370985479475827794341925357974543744867) (1053523508897703902019448632666592612647122075806824872081812879525115243732901735092009905481455097865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1053523508897703902019448632666592612647122075806824872081812879525115243732901735092009905481455097865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1053523508897703902019448632666592612647122075806824872081812879525115243732901735092009905481455097865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (352400575239222187169688260353217762742813421900869401587167602370985479475827794341925357974543744867 : Int) * 1053523508897703902019448632666592612647122075806824872081812879525115243732901735092009905481455097865 = (352400575239222187169688260353217762742813421900869401587167602370985479475827794341925357974543744867 : Int) * 1053523508897703902019448632666592612647122075806824872081812879525115243732901735092009905481455097865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G028082F02LogY ^ 2) * q11EdgeS005G028082F02LogH2)) = q11EdgeS005G028082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082F02LogY ^ 2) 1 4 q11EdgeS005G028082F02LogH2 q11EdgeS005G028082F02LogH1 q11EdgeS005G028082F02LogH2_exact hBridge32
theorem q11EdgeS005G028082F02LogH0_exact : hsum (q11EdgeS005G028082F02LogY ^ 2) 0 6 = q11EdgeS005G028082F02LogH0 := by
  have hBridge1 : q11EdgeS005G028082F02LogY = N3.frac (-155556277423) (2043466978129) := by simp only [q11EdgeS005G028082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2043466978129 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2043466978129 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4175757290703666964340641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-155556277423 : Int) * (-155556277423 : Int) * (4175757290703666964340641 : Int) = (24197755445701339520929 : Int) * 2043466978129 * 2043466978129 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogY) = N3.frac (24197755445701339520929) (4175757290703666964340641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F02LogY ^ 2) = (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogY) := pow_two q11EdgeS005G028082F02LogY
  have hBridge8 : (q11EdgeS005G028082F02LogY ^ 2) = N3.frac (24197755445701339520929) (4175757290703666964340641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F02LogH0 = N3.frac (4407785776145859795794469455886692714388252688001157262696885590730339824744630703843199813099374894250104482470713153234652908) (4399258473207296622486705942537457884911625655216690759934042227335301976910147659566074956149343335508976999080095777851831465) := by simp only [q11EdgeS005G028082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082F02LogH1 = N3.frac (352400575239222187169688260353217762742813421900869401587167602370985479475827794341925357974543744867) (1053523508897703902019448632666592612647122075806824872081812879525115243732901735092009905481455097865) := by simp only [q11EdgeS005G028082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4175757290703666964340641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1053523508897703902019448632666592612647122075806824872081812879525115243732901735092009905481455097865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4399258473207296622486705942537457884911625655216690759934042227335301976910147659566074956149343335508976999080095777851831465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (24197755445701339520929 : Int) * (352400575239222187169688260353217762742813421900869401587167602370985479475827794341925357974543744867 : Int) * (4399258473207296622486705942537457884911625655216690759934042227335301976910147659566074956149343335508976999080095777851831465 : Int) = (8527302938563173307763513349234829476627032784466502762843363395037847834483044277124856950031558741127483390617375382821443 : Int) * 4175757290703666964340641 * 1053523508897703902019448632666592612647122075806824872081812879525115243732901735092009905481455097865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082F02LogY ^ 2) * q11EdgeS005G028082F02LogH1) = N3.frac (8527302938563173307763513349234829476627032784466502762843363395037847834483044277124856950031558741127483390617375382821443) (4399258473207296622486705942537457884911625655216690759934042227335301976910147659566074956149343335508976999080095777851831465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4399258473207296622486705942537457884911625655216690759934042227335301976910147659566074956149343335508976999080095777851831465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4399258473207296622486705942537457884911625655216690759934042227335301976910147659566074956149343335508976999080095777851831465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4399258473207296622486705942537457884911625655216690759934042227335301976910147659566074956149343335508976999080095777851831465 + (8527302938563173307763513349234829476627032784466502762843363395037847834483044277124856950031558741127483390617375382821443 : Int) * 1) * (4399258473207296622486705942537457884911625655216690759934042227335301976910147659566074956149343335508976999080095777851831465 : Int) = (4407785776145859795794469455886692714388252688001157262696885590730339824744630703843199813099374894250104482470713153234652908 : Int) * 1 * 4399258473207296622486705942537457884911625655216690759934042227335301976910147659566074956149343335508976999080095777851831465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G028082F02LogY ^ 2) * q11EdgeS005G028082F02LogH1)) = N3.frac (4407785776145859795794469455886692714388252688001157262696885590730339824744630703843199813099374894250104482470713153234652908) (4399258473207296622486705942537457884911625655216690759934042227335301976910147659566074956149343335508976999080095777851831465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4399258473207296622486705942537457884911625655216690759934042227335301976910147659566074956149343335508976999080095777851831465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4399258473207296622486705942537457884911625655216690759934042227335301976910147659566074956149343335508976999080095777851831465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4407785776145859795794469455886692714388252688001157262696885590730339824744630703843199813099374894250104482470713153234652908 : Int) * 4399258473207296622486705942537457884911625655216690759934042227335301976910147659566074956149343335508976999080095777851831465 = (4407785776145859795794469455886692714388252688001157262696885590730339824744630703843199813099374894250104482470713153234652908 : Int) * 4399258473207296622486705942537457884911625655216690759934042227335301976910147659566074956149343335508976999080095777851831465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G028082F02LogY ^ 2) * q11EdgeS005G028082F02LogH1)) = q11EdgeS005G028082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082F02LogY ^ 2) 0 5 q11EdgeS005G028082F02LogH1 q11EdgeS005G028082F02LogH0 q11EdgeS005G028082F02LogH1_exact hBridge32
theorem q11EdgeS005G028082F02LogP0_exact : (q11EdgeS005G028082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G028082F02LogP0 := by
  have hBridge1 : q11EdgeS005G028082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G028082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G028082F02LogP1_exact : (q11EdgeS005G028082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G028082F02LogP1 := by
  have hBridge1 : q11EdgeS005G028082F02LogP1 = N3.frac (24197755445701339520929) (4175757290703666964340641) := by simp only [q11EdgeS005G028082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F02LogY = N3.frac (-155556277423) (2043466978129) := by simp only [q11EdgeS005G028082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2043466978129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2043466978129 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4175757290703666964340641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-155556277423 : Int) * (-155556277423 : Int) * (4175757290703666964340641 : Int) = (24197755445701339520929 : Int) * 2043466978129 * 2043466978129 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogY) = N3.frac (24197755445701339520929) (4175757290703666964340641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F02LogY ^ 2) = (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogY) := pow_two q11EdgeS005G028082F02LogY
  have hBridge10 : (q11EdgeS005G028082F02LogY ^ 2) = N3.frac (24197755445701339520929) (4175757290703666964340641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4175757290703666964340641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4175757290703666964340641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (24197755445701339520929 : Int) * (4175757290703666964340641 : Int) = (24197755445701339520929 : Int) * 1 * 4175757290703666964340641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F02LogP0 * (q11EdgeS005G028082F02LogY ^ 2)) = N3.frac (24197755445701339520929) (4175757290703666964340641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4175757290703666964340641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4175757290703666964340641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (24197755445701339520929 : Int) * 4175757290703666964340641 = (24197755445701339520929 : Int) * 4175757290703666964340641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082F02LogP0 * (q11EdgeS005G028082F02LogY ^ 2)) = q11EdgeS005G028082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F02LogY ^ 2) 0 q11EdgeS005G028082F02LogP0 q11EdgeS005G028082F02LogP1 q11EdgeS005G028082F02LogP0_exact hBridge19
theorem q11EdgeS005G028082F02LogP2_exact : (q11EdgeS005G028082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G028082F02LogP2 := by
  have hBridge1 : q11EdgeS005G028082F02LogP2 = N3.frac (585531368609968832448198679540426919229023041) (17436948950864829012650350594750152932683884290881) := by simp only [q11EdgeS005G028082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082F02LogP1 = N3.frac (24197755445701339520929) (4175757290703666964340641) := by simp only [q11EdgeS005G028082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F02LogY = N3.frac (-155556277423) (2043466978129) := by simp only [q11EdgeS005G028082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2043466978129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2043466978129 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4175757290703666964340641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-155556277423 : Int) * (-155556277423 : Int) * (4175757290703666964340641 : Int) = (24197755445701339520929 : Int) * 2043466978129 * 2043466978129 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogY) = N3.frac (24197755445701339520929) (4175757290703666964340641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F02LogY ^ 2) = (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogY) := pow_two q11EdgeS005G028082F02LogY
  have hBridge10 : (q11EdgeS005G028082F02LogY ^ 2) = N3.frac (24197755445701339520929) (4175757290703666964340641) := hBridge9.trans hBridge8
  have hInt11 : (4175757290703666964340641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4175757290703666964340641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17436948950864829012650350594750152932683884290881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (24197755445701339520929 : Int) * (24197755445701339520929 : Int) * (17436948950864829012650350594750152932683884290881 : Int) = (585531368609968832448198679540426919229023041 : Int) * 4175757290703666964340641 * 4175757290703666964340641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F02LogP1 * (q11EdgeS005G028082F02LogY ^ 2)) = N3.frac (585531368609968832448198679540426919229023041) (17436948950864829012650350594750152932683884290881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17436948950864829012650350594750152932683884290881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17436948950864829012650350594750152932683884290881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (585531368609968832448198679540426919229023041 : Int) * 17436948950864829012650350594750152932683884290881 = (585531368609968832448198679540426919229023041 : Int) * 17436948950864829012650350594750152932683884290881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082F02LogP1 * (q11EdgeS005G028082F02LogY ^ 2)) = q11EdgeS005G028082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F02LogY ^ 2) 1 q11EdgeS005G028082F02LogP1 q11EdgeS005G028082F02LogP2 q11EdgeS005G028082F02LogP1_exact hBridge19
theorem q11EdgeS005G028082F02LogP3_exact : (q11EdgeS005G028082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G028082F02LogP3 := by
  have hBridge1 : q11EdgeS005G028082F02LogP3 = N3.frac (14168544863410831686203509527894016714516560901808426642607642725089) (72812466709201466489795982850366122853511271622786468348323897184013994721) := by simp only [q11EdgeS005G028082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082F02LogP2 = N3.frac (585531368609968832448198679540426919229023041) (17436948950864829012650350594750152932683884290881) := by simp only [q11EdgeS005G028082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F02LogY = N3.frac (-155556277423) (2043466978129) := by simp only [q11EdgeS005G028082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2043466978129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2043466978129 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4175757290703666964340641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-155556277423 : Int) * (-155556277423 : Int) * (4175757290703666964340641 : Int) = (24197755445701339520929 : Int) * 2043466978129 * 2043466978129 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogY) = N3.frac (24197755445701339520929) (4175757290703666964340641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F02LogY ^ 2) = (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogY) := pow_two q11EdgeS005G028082F02LogY
  have hBridge10 : (q11EdgeS005G028082F02LogY ^ 2) = N3.frac (24197755445701339520929) (4175757290703666964340641) := hBridge9.trans hBridge8
  have hInt11 : (17436948950864829012650350594750152932683884290881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4175757290703666964340641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (72812466709201466489795982850366122853511271622786468348323897184013994721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (585531368609968832448198679540426919229023041 : Int) * (24197755445701339520929 : Int) * (72812466709201466489795982850366122853511271622786468348323897184013994721 : Int) = (14168544863410831686203509527894016714516560901808426642607642725089 : Int) * 17436948950864829012650350594750152932683884290881 * 4175757290703666964340641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F02LogP2 * (q11EdgeS005G028082F02LogY ^ 2)) = N3.frac (14168544863410831686203509527894016714516560901808426642607642725089) (72812466709201466489795982850366122853511271622786468348323897184013994721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (72812466709201466489795982850366122853511271622786468348323897184013994721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (72812466709201466489795982850366122853511271622786468348323897184013994721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14168544863410831686203509527894016714516560901808426642607642725089 : Int) * 72812466709201466489795982850366122853511271622786468348323897184013994721 = (14168544863410831686203509527894016714516560901808426642607642725089 : Int) * 72812466709201466489795982850366122853511271622786468348323897184013994721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082F02LogP2 * (q11EdgeS005G028082F02LogY ^ 2)) = q11EdgeS005G028082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F02LogY ^ 2) 2 q11EdgeS005G028082F02LogP2 q11EdgeS005G028082F02LogP3 q11EdgeS005G028082F02LogP2_exact hBridge19
theorem q11EdgeS005G028082F02LogP4_exact : (q11EdgeS005G028082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G028082F02LogP4 := by
  have hBridge1 : q11EdgeS005G028082F02LogP4 = N3.frac (342846983626263194173575100492418244967705798749253529520753129900898671907732911308887681) (304047188715066061188874064261642889652849083926933585016396213427161686503001943749497808219756161) := by simp only [q11EdgeS005G028082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082F02LogP3 = N3.frac (14168544863410831686203509527894016714516560901808426642607642725089) (72812466709201466489795982850366122853511271622786468348323897184013994721) := by simp only [q11EdgeS005G028082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F02LogY = N3.frac (-155556277423) (2043466978129) := by simp only [q11EdgeS005G028082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2043466978129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2043466978129 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4175757290703666964340641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-155556277423 : Int) * (-155556277423 : Int) * (4175757290703666964340641 : Int) = (24197755445701339520929 : Int) * 2043466978129 * 2043466978129 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogY) = N3.frac (24197755445701339520929) (4175757290703666964340641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F02LogY ^ 2) = (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogY) := pow_two q11EdgeS005G028082F02LogY
  have hBridge10 : (q11EdgeS005G028082F02LogY ^ 2) = N3.frac (24197755445701339520929) (4175757290703666964340641) := hBridge9.trans hBridge8
  have hInt11 : (72812466709201466489795982850366122853511271622786468348323897184013994721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4175757290703666964340641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (304047188715066061188874064261642889652849083926933585016396213427161686503001943749497808219756161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14168544863410831686203509527894016714516560901808426642607642725089 : Int) * (24197755445701339520929 : Int) * (304047188715066061188874064261642889652849083926933585016396213427161686503001943749497808219756161 : Int) = (342846983626263194173575100492418244967705798749253529520753129900898671907732911308887681 : Int) * 72812466709201466489795982850366122853511271622786468348323897184013994721 * 4175757290703666964340641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F02LogP3 * (q11EdgeS005G028082F02LogY ^ 2)) = N3.frac (342846983626263194173575100492418244967705798749253529520753129900898671907732911308887681) (304047188715066061188874064261642889652849083926933585016396213427161686503001943749497808219756161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (304047188715066061188874064261642889652849083926933585016396213427161686503001943749497808219756161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (304047188715066061188874064261642889652849083926933585016396213427161686503001943749497808219756161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (342846983626263194173575100492418244967705798749253529520753129900898671907732911308887681 : Int) * 304047188715066061188874064261642889652849083926933585016396213427161686503001943749497808219756161 = (342846983626263194173575100492418244967705798749253529520753129900898671907732911308887681 : Int) * 304047188715066061188874064261642889652849083926933585016396213427161686503001943749497808219756161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082F02LogP3 * (q11EdgeS005G028082F02LogY ^ 2)) = q11EdgeS005G028082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F02LogY ^ 2) 3 q11EdgeS005G028082F02LogP3 q11EdgeS005G028082F02LogP4 q11EdgeS005G028082F02LogP3_exact hBridge19
theorem q11EdgeS005G028082F02LogP5_exact : (q11EdgeS005G028082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G028082F02LogP5 := by
  have hBridge1 : q11EdgeS005G028082F02LogP5 = N3.frac (8296127465084688191065115298840996233435202484765173533617289047350710507636586172032680710319034777532409775649) (1269627264994890800140463475479785825371320535416072369389333976142944293480562095112864345209045695673586435520951162439201) := by simp only [q11EdgeS005G028082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082F02LogP4 = N3.frac (342846983626263194173575100492418244967705798749253529520753129900898671907732911308887681) (304047188715066061188874064261642889652849083926933585016396213427161686503001943749497808219756161) := by simp only [q11EdgeS005G028082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F02LogY = N3.frac (-155556277423) (2043466978129) := by simp only [q11EdgeS005G028082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2043466978129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2043466978129 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4175757290703666964340641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-155556277423 : Int) * (-155556277423 : Int) * (4175757290703666964340641 : Int) = (24197755445701339520929 : Int) * 2043466978129 * 2043466978129 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogY) = N3.frac (24197755445701339520929) (4175757290703666964340641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F02LogY ^ 2) = (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogY) := pow_two q11EdgeS005G028082F02LogY
  have hBridge10 : (q11EdgeS005G028082F02LogY ^ 2) = N3.frac (24197755445701339520929) (4175757290703666964340641) := hBridge9.trans hBridge8
  have hInt11 : (304047188715066061188874064261642889652849083926933585016396213427161686503001943749497808219756161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4175757290703666964340641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1269627264994890800140463475479785825371320535416072369389333976142944293480562095112864345209045695673586435520951162439201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (342846983626263194173575100492418244967705798749253529520753129900898671907732911308887681 : Int) * (24197755445701339520929 : Int) * (1269627264994890800140463475479785825371320535416072369389333976142944293480562095112864345209045695673586435520951162439201 : Int) = (8296127465084688191065115298840996233435202484765173533617289047350710507636586172032680710319034777532409775649 : Int) * 304047188715066061188874064261642889652849083926933585016396213427161686503001943749497808219756161 * 4175757290703666964340641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F02LogP4 * (q11EdgeS005G028082F02LogY ^ 2)) = N3.frac (8296127465084688191065115298840996233435202484765173533617289047350710507636586172032680710319034777532409775649) (1269627264994890800140463475479785825371320535416072369389333976142944293480562095112864345209045695673586435520951162439201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1269627264994890800140463475479785825371320535416072369389333976142944293480562095112864345209045695673586435520951162439201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1269627264994890800140463475479785825371320535416072369389333976142944293480562095112864345209045695673586435520951162439201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8296127465084688191065115298840996233435202484765173533617289047350710507636586172032680710319034777532409775649 : Int) * 1269627264994890800140463475479785825371320535416072369389333976142944293480562095112864345209045695673586435520951162439201 = (8296127465084688191065115298840996233435202484765173533617289047350710507636586172032680710319034777532409775649 : Int) * 1269627264994890800140463475479785825371320535416072369389333976142944293480562095112864345209045695673586435520951162439201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082F02LogP4 * (q11EdgeS005G028082F02LogY ^ 2)) = q11EdgeS005G028082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F02LogY ^ 2) 4 q11EdgeS005G028082F02LogP4 q11EdgeS005G028082F02LogP5 q11EdgeS005G028082F02LogP4_exact hBridge19
theorem q11EdgeS005G028082F02LogP6_exact : (q11EdgeS005G028082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G028082F02LogP6 := by
  have hBridge1 : q11EdgeS005G028082F02LogP6 = N3.frac (200747663546485463123401508462417470378764454947706545782086963818800217587682583229589116117995317742686003590306088523629586030057921) (5301655308278571834843538767734947212327355636550548396812478318600731196521062797947117471844809781430538371999981801184023377373445727180215867841) := by simp only [q11EdgeS005G028082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082F02LogP5 = N3.frac (8296127465084688191065115298840996233435202484765173533617289047350710507636586172032680710319034777532409775649) (1269627264994890800140463475479785825371320535416072369389333976142944293480562095112864345209045695673586435520951162439201) := by simp only [q11EdgeS005G028082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F02LogY = N3.frac (-155556277423) (2043466978129) := by simp only [q11EdgeS005G028082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2043466978129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2043466978129 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4175757290703666964340641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-155556277423 : Int) * (-155556277423 : Int) * (4175757290703666964340641 : Int) = (24197755445701339520929 : Int) * 2043466978129 * 2043466978129 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogY) = N3.frac (24197755445701339520929) (4175757290703666964340641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F02LogY ^ 2) = (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogY) := pow_two q11EdgeS005G028082F02LogY
  have hBridge10 : (q11EdgeS005G028082F02LogY ^ 2) = N3.frac (24197755445701339520929) (4175757290703666964340641) := hBridge9.trans hBridge8
  have hInt11 : (1269627264994890800140463475479785825371320535416072369389333976142944293480562095112864345209045695673586435520951162439201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4175757290703666964340641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5301655308278571834843538767734947212327355636550548396812478318600731196521062797947117471844809781430538371999981801184023377373445727180215867841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8296127465084688191065115298840996233435202484765173533617289047350710507636586172032680710319034777532409775649 : Int) * (24197755445701339520929 : Int) * (5301655308278571834843538767734947212327355636550548396812478318600731196521062797947117471844809781430538371999981801184023377373445727180215867841 : Int) = (200747663546485463123401508462417470378764454947706545782086963818800217587682583229589116117995317742686003590306088523629586030057921 : Int) * 1269627264994890800140463475479785825371320535416072369389333976142944293480562095112864345209045695673586435520951162439201 * 4175757290703666964340641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F02LogP5 * (q11EdgeS005G028082F02LogY ^ 2)) = N3.frac (200747663546485463123401508462417470378764454947706545782086963818800217587682583229589116117995317742686003590306088523629586030057921) (5301655308278571834843538767734947212327355636550548396812478318600731196521062797947117471844809781430538371999981801184023377373445727180215867841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5301655308278571834843538767734947212327355636550548396812478318600731196521062797947117471844809781430538371999981801184023377373445727180215867841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5301655308278571834843538767734947212327355636550548396812478318600731196521062797947117471844809781430538371999981801184023377373445727180215867841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (200747663546485463123401508462417470378764454947706545782086963818800217587682583229589116117995317742686003590306088523629586030057921 : Int) * 5301655308278571834843538767734947212327355636550548396812478318600731196521062797947117471844809781430538371999981801184023377373445727180215867841 = (200747663546485463123401508462417470378764454947706545782086963818800217587682583229589116117995317742686003590306088523629586030057921 : Int) * 5301655308278571834843538767734947212327355636550548396812478318600731196521062797947117471844809781430538371999981801184023377373445727180215867841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082F02LogP5 * (q11EdgeS005G028082F02LogY ^ 2)) = q11EdgeS005G028082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F02LogY ^ 2) 5 q11EdgeS005G028082F02LogP5 q11EdgeS005G028082F02LogP6 q11EdgeS005G028082F02LogP5_exact hBridge19
def q11EdgeS005G028082F02LogPositive : QI := ⟨((2118647881229 : Rat) / 1099511627776), ((2118647881231 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G028082F02LogPositive_exact : logPos q11EdgeS005G028082F02LogArgument q11EdgeS005G028082F02LogK = q11EdgeS005G028082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G028082F02LogArgument q11EdgeS005G028082F02LogK q11EdgeS005G028082F02LogDown q11EdgeS005G028082F02LogUp q11EdgeS005G028082F02LogY q11EdgeS005G028082F02LogH0 q11EdgeS005G028082F02LogP6 q11EdgeS005G028082F02LogPositive
    q11EdgeS005G028082F02LogDown_exact q11EdgeS005G028082F02LogUp_exact q11EdgeS005G028082F02LogY_exact q11EdgeS005G028082F02LogH0_exact q11EdgeS005G028082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082F02LogDown = N3.frac (943955350353) (1099511627776) := by simp only [q11EdgeS005G028082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082F02LogUp = N3.frac (471977675177) (549755813888) := by simp only [q11EdgeS005G028082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G028082F02LogY = N3.frac (-155556277423) (2043466978129) := by simp only [q11EdgeS005G028082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G028082F02LogH0 = N3.frac (4407785776145859795794469455886692714388252688001157262696885590730339824744630703843199813099374894250104482470713153234652908) (4399258473207296622486705942537457884911625655216690759934042227335301976910147659566074956149343335508976999080095777851831465) := by simp only [q11EdgeS005G028082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G028082F02LogP6 = N3.frac (200747663546485463123401508462417470378764454947706545782086963818800217587682583229589116117995317742686003590306088523629586030057921) (5301655308278571834843538767734947212327355636550548396812478318600731196521062797947117471844809781430538371999981801184023377373445727180215867841) := by simp only [q11EdgeS005G028082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (943955350353 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G028082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2043466978129 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-155556277423 : Int) * 1 < (0 : Int) * 2043466978129 := by decide +kernel
  have hBridge16 : q11EdgeS005G028082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G028082F02LogY) = N3.frac (155556277423) (2043466978129) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-155556277423) (2043466978129))
  have hInt18 : (2043466978129 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4399258473207296622486705942537457884911625655216690759934042227335301976910147659566074956149343335508976999080095777851831465 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8989739418253312739746257101872445782469963541886520711885893857648749970800259170448669030048004811840234610462370131998773730891749028985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-155556277423 : Int) * (4407785776145859795794469455886692714388252688001157262696885590730339824744630703843199813099374894250104482470713153234652908 : Int) * (8989739418253312739746257101872445782469963541886520711885893857648749970800259170448669030048004811840234610462370131998773730891749028985 : Int) = (-685658747015298742107466619369010232333331938866933482501128024109739978961040973896716542418508110517850540421950095737224777573961696084 : Int) * 2043466978129 * 4399258473207296622486705942537457884911625655216690759934042227335301976910147659566074956149343335508976999080095777851831465 := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogH0) = N3.frac (-685658747015298742107466619369010232333331938866933482501128024109739978961040973896716542418508110517850540421950095737224777573961696084) (8989739418253312739746257101872445782469963541886520711885893857648749970800259170448669030048004811840234610462370131998773730891749028985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (8989739418253312739746257101872445782469963541886520711885893857648749970800259170448669030048004811840234610462370131998773730891749028985 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8989739418253312739746257101872445782469963541886520711885893857648749970800259170448669030048004811840234610462370131998773730891749028985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-685658747015298742107466619369010232333331938866933482501128024109739978961040973896716542418508110517850540421950095737224777573961696084 : Int) * (8989739418253312739746257101872445782469963541886520711885893857648749970800259170448669030048004811840234610462370131998773730891749028985 : Int) = (-1371317494030597484214933238738020464666663877733866965002256048219479957922081947793433084837016221035701080843900191474449555147923392168 : Int) * 1 * 8989739418253312739746257101872445782469963541886520711885893857648749970800259170448669030048004811840234610462370131998773730891749028985 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogH0)) = N3.frac (-1371317494030597484214933238738020464666663877733866965002256048219479957922081947793433084837016221035701080843900191474449555147923392168) (8989739418253312739746257101872445782469963541886520711885893857648749970800259170448669030048004811840234610462370131998773730891749028985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2043466978129 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5301655308278571834843538767734947212327355636550548396812478318600731196521062797947117471844809781430538371999981801184023377373445727180215867841 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10833757551889585104271577035223992986001913959743444353792160645590367069844714633420437844936891682912683225748382077308510725195407733249142679650943501449489 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (155556277423 : Int) * (200747663546485463123401508462417470378764454947706545782086963818800217587682583229589116117995317742686003590306088523629586030057921 : Int) * (10833757551889585104271577035223992986001913959743444353792160645590367069844714633420437844936891682912683225748382077308510725195407733249142679650943501449489 : Int) = (31227559242656156758260481133796494191480968441816824393271370247709050150082315744527251849152240449396298103672827939867720375382335175834617583 : Int) * 2043466978129 * 5301655308278571834843538767734947212327355636550548396812478318600731196521062797947117471844809781430538371999981801184023377373445727180215867841 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G028082F02LogY) * q11EdgeS005G028082F02LogP6) = N3.frac (31227559242656156758260481133796494191480968441816824393271370247709050150082315744527251849152240449396298103672827939867720375382335175834617583) (10833757551889585104271577035223992986001913959743444353792160645590367069844714633420437844936891682912683225748382077308510725195407733249142679650943501449489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2043466978129 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2043466978129 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4175757290703666964340641 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-155556277423 : Int) * (-155556277423 : Int) * (4175757290703666964340641 : Int) = (24197755445701339520929 : Int) * 2043466978129 * 2043466978129 := by decide +kernel
  have hBridge37 : (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogY) = N3.frac (24197755445701339520929) (4175757290703666964340641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G028082F02LogY ^ 2) = (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogY) := pow_two q11EdgeS005G028082F02LogY
  have hBridge39 : (q11EdgeS005G028082F02LogY ^ 2) = N3.frac (24197755445701339520929) (4175757290703666964340641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4175757290703666964340641 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4175757290703666964340641 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4175757290703666964340641 - (24197755445701339520929 : Int) * 1) * (4175757290703666964340641 : Int) = (4151559535257965624819712 : Int) * 1 * 4175757290703666964340641 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G028082F02LogY ^ 2)) = N3.frac (4151559535257965624819712) (4175757290703666964340641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (10833757551889585104271577035223992986001913959743444353792160645590367069844714633420437844936891682912683225748382077308510725195407733249142679650943501449489 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4175757290703666964340641 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (10770977893602867906501199780903627979640852507818890514569955464414733943340353340382627680255737718832275495787054057753599516139255732316001457196319478120448 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4151559535257965624819712 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (31227559242656156758260481133796494191480968441816824393271370247709050150082315744527251849152240449396298103672827939867720375382335175834617583 : Int) * 4175757290703666964340641 * (10770977893602867906501199780903627979640852507818890514569955464414733943340353340382627680255737718832275495787054057753599516139255732316001457196319478120448 : Int) = (31227559242656156758260481133796494191480968441816824393271370247709050150082315744527251849152240449396298103672827939867720375382335175834617583 : Int) * 10833757551889585104271577035223992986001913959743444353792160645590367069844714633420437844936891682912683225748382077308510725195407733249142679650943501449489 * (4151559535257965624819712 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G028082F02LogY) * q11EdgeS005G028082F02LogP6) / ((1 : Rat) - (q11EdgeS005G028082F02LogY ^ 2))) = N3.frac (31227559242656156758260481133796494191480968441816824393271370247709050150082315744527251849152240449396298103672827939867720375382335175834617583) (10770977893602867906501199780903627979640852507818890514569955464414733943340353340382627680255737718832275495787054057753599516139255732316001457196319478120448) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (10770977893602867906501199780903627979640852507818890514569955464414733943340353340382627680255737718832275495787054057753599516139255732316001457196319478120448 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (5385488946801433953250599890451813989820426253909445257284977732207366971670176670191313840127868859416137747893527028876799758069627866158000728598159739060224 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (31227559242656156758260481133796494191480968441816824393271370247709050150082315744527251849152240449396298103672827939867720375382335175834617583 : Int) * (5385488946801433953250599890451813989820426253909445257284977732207366971670176670191313840127868859416137747893527028876799758069627866158000728598159739060224 : Int) = (31227559242656156758260481133796494191480968441816824393271370247709050150082315744527251849152240449396298103672827939867720375382335175834617583 : Int) * 1 * 10770977893602867906501199780903627979640852507818890514569955464414733943340353340382627680255737718832275495787054057753599516139255732316001457196319478120448 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G028082F02LogY) * q11EdgeS005G028082F02LogP6) / ((1 : Rat) - (q11EdgeS005G028082F02LogY ^ 2)))) = N3.frac (31227559242656156758260481133796494191480968441816824393271370247709050150082315744527251849152240449396298103672827939867720375382335175834617583) (5385488946801433953250599890451813989820426253909445257284977732207366971670176670191313840127868859416137747893527028876799758069627866158000728598159739060224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS005G028082F02LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G028082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G028082F02LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G028082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((471977675177 : Int) * 1099511627776 - (943955350353 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G028082F02LogUp - q11EdgeS005G028082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (943955350353 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (943955350353 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (943955350353 : Int) = (1 : Int) * 1099511627776 * (943955350353 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G028082F02LogUp - q11EdgeS005G028082F02LogDown) / q11EdgeS005G028082F02LogDown) = N3.frac (1) (943955350353) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (8989739418253312739746257101872445782469963541886520711885893857648749970800259170448669030048004811840234610462370131998773730891749028985 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (5385488946801433953250599890451813989820426253909445257284977732207366971670176670191313840127868859416137747893527028876799758069627866158000728598159739060224 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (2073413244518552072001480957823948386080864107755136424054716426899836284093018018023655828449229510875213032939007906117567906856806728470830280510291499538186240 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1371317494030597484214933238738020464666663877733866965002256048219479957922081947793433084837016221035701080843900191474449555147923392168 : Int) * 5385488946801433953250599890451813989820426253909445257284977732207366971670176670191313840127868859416137747893527028876799758069627866158000728598159739060224 - (31227559242656156758260481133796494191480968441816824393271370247709050150082315744527251849152240449396298103672827939867720375382335175834617583 : Int) * 8989739418253312739746257101872445782469963541886520711885893857648749970800259170448669030048004811840234610462370131998773730891749028985) * (2073413244518552072001480957823948386080864107755136424054716426899836284093018018023655828449229510875213032939007906117567906856806728470830280510291499538186240 : Int) = (-316283678789388986027715246922929972237581222479765704691035903455267992397293125957204965138754567425979081733840599945829054228701886156164810298722108131814767 : Int) * 8989739418253312739746257101872445782469963541886520711885893857648749970800259170448669030048004811840234610462370131998773730891749028985 * 5385488946801433953250599890451813989820426253909445257284977732207366971670176670191313840127868859416137747893527028876799758069627866158000728598159739060224 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082F02LogY) * q11EdgeS005G028082F02LogP6) / ((1 : Rat) - (q11EdgeS005G028082F02LogY ^ 2))))) = N3.frac (-316283678789388986027715246922929972237581222479765704691035903455267992397293125957204965138754567425979081733840599945829054228701886156164810298722108131814767) (2073413244518552072001480957823948386080864107755136424054716426899836284093018018023655828449229510875213032939007906117567906856806728470830280510291499538186240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G028082F02LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2073413244518552072001480957823948386080864107755136424054716426899836284093018018023655828449229510875213032939007906117567906856806728470830280510291499538186240 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (197736095859389502716205688269038046463095103049768106847259180726989391717244912912717421383784247481843283933544912921673575101547882887919452715901517824000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-316283678789388986027715246922929972237581222479765704691035903455267992397293125957204965138754567425979081733840599945829054228701886156164810298722108131814767 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 2073413244518552072001480957823948386080864107755136424054716426899836284093018018023655828449229510875213032939007906117567906856806728470830280510291499538186240) * (197736095859389502716205688269038046463095103049768106847259180726989391717244912912717421383784247481843283933544912921673575101547882887919452715901517824000000000000000000000 : Int) = (381017489903608279743096805167795511324674446149002343202060236957141907705386565702340997232105559877527096227238360503953281373999157250491274999878895526358103923581449536449 : Int) * 2073413244518552072001480957823948386080864107755136424054716426899836284093018018023655828449229510875213032939007906117567906856806728470830280510291499538186240 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082F02LogY) * q11EdgeS005G028082F02LogP6) / ((1 : Rat) - (q11EdgeS005G028082F02LogY ^ 2))))) + ((q11EdgeS005G028082F02LogK : Rat) * L2.lo)) = N3.frac (381017489903608279743096805167795511324674446149002343202060236957141907705386565702340997232105559877527096227238360503953281373999157250491274999878895526358103923581449536449) (197736095859389502716205688269038046463095103049768106847259180726989391717244912912717421383784247481843283933544912921673575101547882887919452715901517824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (8989739418253312739746257101872445782469963541886520711885893857648749970800259170448669030048004811840234610462370131998773730891749028985 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5385488946801433953250599890451813989820426253909445257284977732207366971670176670191313840127868859416137747893527028876799758069627866158000728598159739060224 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (691137748172850690667160319274649462026954702585045474684905475633278761364339339341218609483076503625071010979669302039189302285602242823610093503430499846062080 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1371317494030597484214933238738020464666663877733866965002256048219479957922081947793433084837016221035701080843900191474449555147923392168 : Int) * 5385488946801433953250599890451813989820426253909445257284977732207366971670176670191313840127868859416137747893527028876799758069627866158000728598159739060224 + (31227559242656156758260481133796494191480968441816824393271370247709050150082315744527251849152240449396298103672827939867720375382335175834617583 : Int) * 8989739418253312739746257101872445782469963541886520711885893857648749970800259170448669030048004811840234610462370131998773730891749028985) * (691137748172850690667160319274649462026954702585045474684905475633278761364339339341218609483076503625071010979669302039189302285602242823610093503430499846062080 : Int) = (-105427892929788313602366133894075370555702733059746088115111901500161724480734129996196467251877093814018411502898188265429742050396062670491921966878905158758619 : Int) * 8989739418253312739746257101872445782469963541886520711885893857648749970800259170448669030048004811840234610462370131998773730891749028985 * 5385488946801433953250599890451813989820426253909445257284977732207366971670176670191313840127868859416137747893527028876799758069627866158000728598159739060224 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082F02LogY) * q11EdgeS005G028082F02LogP6) / ((1 : Rat) - (q11EdgeS005G028082F02LogY ^ 2))))) = N3.frac (-105427892929788313602366133894075370555702733059746088115111901500161724480734129996196467251877093814018411502898188265429742050396062670491921966878905158758619) (691137748172850690667160319274649462026954702585045474684905475633278761364339339341218609483076503625071010979669302039189302285602242823610093503430499846062080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (691137748172850690667160319274649462026954702585045474684905475633278761364339339341218609483076503625071010979669302039189302285602242823610093503430499846062080 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (943955350353 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (2073413244518552072001480957823948386080864107755136424054716426899836284093018018023655828449229510875213032939007906117567906856806728470830280510291499538186240 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-105427892929788313602366133894075370555702733059746088115111901500161724480734129996196467251877093814018411502898188265429742050396062670491921966878905158758619 : Int) * 943955350353 + (1 : Int) * 691137748172850690667160319274649462026954702585045474684905475633278761364339339341218609483076503625071010979669302039189302285602242823610093503430499846062080) * (2073413244518552072001480957823948386080864107755136424054716426899836284093018018023655828449229510875213032939007906117567906856806728470830280510291499538186240 : Int) = (-316283678787168424580199341420629932689489716263725851985387477223640996227492137297823573882328461992837287658452889917489400848115082302744944667101834419589777 : Int) * 691137748172850690667160319274649462026954702585045474684905475633278761364339339341218609483076503625071010979669302039189302285602242823610093503430499846062080 * 943955350353 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082F02LogY) * q11EdgeS005G028082F02LogP6) / ((1 : Rat) - (q11EdgeS005G028082F02LogY ^ 2))))) + ((q11EdgeS005G028082F02LogUp - q11EdgeS005G028082F02LogDown) / q11EdgeS005G028082F02LogDown)) = N3.frac (-316283678787168424580199341420629932689489716263725851985387477223640996227492137297823573882328461992837287658452889917489400848115082302744944667101834419589777) (2073413244518552072001480957823948386080864107755136424054716426899836284093018018023655828449229510875213032939007906117567906856806728470830280510291499538186240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G028082F02LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2073413244518552072001480957823948386080864107755136424054716426899836284093018018023655828449229510875213032939007906117567906856806728470830280510291499538186240 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (197736095859389502716205688269038046463095103049768106847259180726989391717244912912717421383784247481843283933544912921673575101547882887919452715901517824000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-316283678787168424580199341420629932689489716263725851985387477223640996227492137297823573882328461992837287658452889917489400848115082302744944667101834419589777 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 2073413244518552072001480957823948386080864107755136424054716426899836284093018018023655828449229510875213032939007906117567906856806728470830280510291499538186240) * (197736095859389502716205688269038046463095103049768106847259180726989391717244912912717421383784247481843283933544912921673575101547882887919452715901517824000000000000000000000 : Int) = (381017489903820048985739793872081676158133913950049830257256142504750512655525147735506061100504718306407097444196921310319752901041911192196270093433458466730330718923978308671 : Int) * 2073413244518552072001480957823948386080864107755136424054716426899836284093018018023655828449229510875213032939007906117567906856806728470830280510291499538186240 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082F02LogY) * q11EdgeS005G028082F02LogP6) / ((1 : Rat) - (q11EdgeS005G028082F02LogY ^ 2))))) + ((q11EdgeS005G028082F02LogUp - q11EdgeS005G028082F02LogDown) / q11EdgeS005G028082F02LogDown)) + ((q11EdgeS005G028082F02LogK : Rat) * L2.hi)) = N3.frac (381017489903820048985739793872081676158133913950049830257256142504750512655525147735506061100504718306407097444196921310319752901041911192196270093433458466730330718923978308671) (197736095859389502716205688269038046463095103049768106847259180726989391717244912912717421383784247481843283933544912921673575101547882887919452715901517824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (197736095859389502716205688269038046463095103049768106847259180726989391717244912912717421383784247481843283933544912921673575101547882887919452715901517824000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2118647881229 : Int) * 197736095859389502716205688269038046463095103049768106847259180726989391717244912912717421383784247481843283933544912921673575101547882887919452715901517824000000000000000000000 ≤ (381017489903608279743096805167795511324674446149002343202060236957141907705386565702340997232105559877527096227238360503953281373999157250491274999878895526358103923581449536449 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (381017489903608279743096805167795511324674446149002343202060236957141907705386565702340997232105559877527096227238360503953281373999157250491274999878895526358103923581449536449 : Int) * 1099511627776 < ((2118647881229 : Int)+1) * 197736095859389502716205688269038046463095103049768106847259180726989391717244912912717421383784247481843283933544912921673575101547882887919452715901517824000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082F02LogY) * q11EdgeS005G028082F02LogP6) / ((1 : Rat) - (q11EdgeS005G028082F02LogY ^ 2))))) + ((q11EdgeS005G028082F02LogK : Rat) * L2.lo))) = N3.frac (2118647881229) 1099511627776 := root129_rdn_cert (2118647881229 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (197736095859389502716205688269038046463095103049768106847259180726989391717244912912717421383784247481843283933544912921673575101547882887919452715901517824000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2118647881231 : Int)-1) * 197736095859389502716205688269038046463095103049768106847259180726989391717244912912717421383784247481843283933544912921673575101547882887919452715901517824000000000000000000000 < (381017489903820048985739793872081676158133913950049830257256142504750512655525147735506061100504718306407097444196921310319752901041911192196270093433458466730330718923978308671 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (381017489903820048985739793872081676158133913950049830257256142504750512655525147735506061100504718306407097444196921310319752901041911192196270093433458466730330718923978308671 : Int) * 1099511627776 ≤ (2118647881231 : Int) * 197736095859389502716205688269038046463095103049768106847259180726989391717244912912717421383784247481843283933544912921673575101547882887919452715901517824000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082F02LogY) * q11EdgeS005G028082F02LogP6) / ((1 : Rat) - (q11EdgeS005G028082F02LogY ^ 2))))) + ((q11EdgeS005G028082F02LogUp - q11EdgeS005G028082F02LogDown) / q11EdgeS005G028082F02LogDown)) + ((q11EdgeS005G028082F02LogK : Rat) * L2.hi))) = N3.frac (2118647881231) 1099511627776 := root129_rup_cert (2118647881231 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G028082F02LogPositive.lo = N3.frac (2118647881229) (1099511627776) := by simp only [q11EdgeS005G028082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G028082F02LogPositive.hi = N3.frac (2118647881231) (1099511627776) := by simp only [q11EdgeS005G028082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2118647881229 : Int) * 1099511627776 = (2118647881229 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082F02LogY) * q11EdgeS005G028082F02LogP6) / ((1 : Rat) - (q11EdgeS005G028082F02LogY ^ 2))))) + ((q11EdgeS005G028082F02LogK : Rat) * L2.lo))) = q11EdgeS005G028082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2118647881231 : Int) * 1099511627776 = (2118647881231 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G028082F02LogY * q11EdgeS005G028082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082F02LogY) * q11EdgeS005G028082F02LogP6) / ((1 : Rat) - (q11EdgeS005G028082F02LogY ^ 2))))) + ((q11EdgeS005G028082F02LogUp - q11EdgeS005G028082F02LogDown) / q11EdgeS005G028082F02LogDown)) + ((q11EdgeS005G028082F02LogK : Rat) * L2.hi))) = q11EdgeS005G028082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G028082F02LogValue : QI := ⟨((2118647881229 : Rat) / 1099511627776), ((2118647881231 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G028082F02LogValue_exact : logI q11EdgeS005G028082F02LogArgument = q11EdgeS005G028082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G028082F02LogArgument q11EdgeS005G028082F02LogK q11EdgeS005G028082F02LogPositive q11EdgeS005G028082F02LogValue q11EdgeS005G028082F02LogK_exact q11EdgeS005G028082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082F02LogArgument = N3.frac (1783355929809551867899767706243587104469332921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (259654837031674863180278301880710348025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 259654837031674863180278301880710348025000000 < (1783355929809551867899767706243587104469332921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G028082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082F02LogPositive.lo = N3.frac (2118647881229) (1099511627776) := by simp only [q11EdgeS005G028082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G028082F02LogPositive.hi = N3.frac (2118647881231) (1099511627776) := by simp only [q11EdgeS005G028082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G028082F02LogValue.lo = N3.frac (2118647881229) (1099511627776) := by simp only [q11EdgeS005G028082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G028082F02LogValue.hi = N3.frac (2118647881231) (1099511627776) := by simp only [q11EdgeS005G028082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2118647881229 : Int) * 1099511627776 = (2118647881229 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G028082F02LogPositive.lo = q11EdgeS005G028082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2118647881231 : Int) * 1099511627776 = (2118647881231 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G028082F02LogPositive.hi = q11EdgeS005G028082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G028082F02AtanMagnitude : Rat := ((41059978136155213837589 : Rat) / 9870872568725000000000)
def q11EdgeS005G028082F02AtanReduced : Rat := ((9870872568725000000000 : Rat) / 41059978136155213837589)
def q11EdgeS005G028082F02AtanRatio : Rat := ((-1576487861255213837589 : Rat) / 174110785113345855350356)
def q11EdgeS005G028082F02AtanDown : Rat := ((-2488884783 : Rat) / 274877906944)
def q11EdgeS005G028082F02AtanUp : Rat := ((-9955539131 : Rat) / 1099511627776)
def q11EdgeS005G028082F02AtanIndex : Nat := 1
theorem q11EdgeS005G028082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G028082F02AtanArgument = q11EdgeS005G028082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G028082F02AtanArgument = N3.frac (41059978136155213837589) (9870872568725000000000) := by simp only [q11EdgeS005G028082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 9870872568725000000000 ≤ (41059978136155213837589 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G028082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G028082F02AtanMagnitude = N3.frac (41059978136155213837589) (9870872568725000000000) := by simp only [q11EdgeS005G028082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (41059978136155213837589 : Int) * 9870872568725000000000 = (41059978136155213837589 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G028082F02AtanArgument = q11EdgeS005G028082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G028082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G028082F02AtanMagnitude = q11EdgeS005G028082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G028082F02AtanMagnitude = N3.frac (41059978136155213837589) (9870872568725000000000) := by simp only [q11EdgeS005G028082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 9870872568725000000000 < (41059978136155213837589 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G028082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (41059978136155213837589 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (41059978136155213837589 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 9870872568725000000000 * (41059978136155213837589 : Int) = (9870872568725000000000 : Int) * 1 * (41059978136155213837589 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G028082F02AtanMagnitude) = N3.frac (9870872568725000000000) (41059978136155213837589) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G028082F02AtanReduced = N3.frac (9870872568725000000000) (41059978136155213837589) := by simp only [q11EdgeS005G028082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (41059978136155213837589 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (41059978136155213837589 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9870872568725000000000 : Int) * 41059978136155213837589 = (9870872568725000000000 : Int) * 41059978136155213837589 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G028082F02AtanMagnitude) = q11EdgeS005G028082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G028082F02AtanIndex_exact : atIdx q11EdgeS005G028082F02AtanReduced = q11EdgeS005G028082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G028082F02AtanReduced = N3.frac (9870872568725000000000) (41059978136155213837589) := by simp only [q11EdgeS005G028082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (41059978136155213837589 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 41059978136155213837589 ≤ (9870872568725000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G028082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (41059978136155213837589 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (9870872568725000000000 : Int) * 8 < (3 : Int) * 41059978136155213837589 := by decide +kernel
  have hBridge25 : q11EdgeS005G028082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G028082F02AtanIndex]
theorem q11EdgeS005G028082F02AtanRatio_exact : (q11EdgeS005G028082F02AtanReduced - (q11EdgeS005G028082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G028082F02AtanReduced * ((q11EdgeS005G028082F02AtanIndex : Rat) / 4)) = q11EdgeS005G028082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G028082F02AtanReduced = N3.frac (9870872568725000000000) (41059978136155213837589) := by simp only [q11EdgeS005G028082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G028082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G028082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G028082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G028082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (41059978136155213837589 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (164239912544620855350356 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((9870872568725000000000 : Int) * 4 - (1 : Int) * 41059978136155213837589) * (164239912544620855350356 : Int) = (-1576487861255213837589 : Int) * 41059978136155213837589 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G028082F02AtanReduced - ((q11EdgeS005G028082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1576487861255213837589) (164239912544620855350356) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (41059978136155213837589 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (41059978136155213837589 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9870872568725000000000 : Int) * (1 : Int) * (41059978136155213837589 : Int) = (2467718142181250000000 : Int) * 41059978136155213837589 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082F02AtanReduced * ((q11EdgeS005G028082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (2467718142181250000000) (41059978136155213837589) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (41059978136155213837589 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (41059978136155213837589 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 41059978136155213837589 + (2467718142181250000000 : Int) * 1) * (41059978136155213837589 : Int) = (43527696278336463837589 : Int) * 1 * 41059978136155213837589 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G028082F02AtanReduced * ((q11EdgeS005G028082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (43527696278336463837589) (41059978136155213837589) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (164239912544620855350356 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (41059978136155213837589 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (174110785113345855350356 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (43527696278336463837589 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-1576487861255213837589 : Int) * 41059978136155213837589 * (174110785113345855350356 : Int) = (-1576487861255213837589 : Int) * 164239912544620855350356 * (43527696278336463837589 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G028082F02AtanReduced - ((q11EdgeS005G028082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G028082F02AtanReduced * ((q11EdgeS005G028082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1576487861255213837589) (174110785113345855350356) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G028082F02AtanRatio = N3.frac (-1576487861255213837589) (174110785113345855350356) := by simp only [q11EdgeS005G028082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (174110785113345855350356 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (174110785113345855350356 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-1576487861255213837589 : Int) * 174110785113345855350356 = (-1576487861255213837589 : Int) * 174110785113345855350356 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G028082F02AtanReduced - ((q11EdgeS005G028082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G028082F02AtanReduced * ((q11EdgeS005G028082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G028082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G028082F02AtanDown_exact : rdn q11EdgeS005G028082F02AtanRatio = q11EdgeS005G028082F02AtanDown := by
  have hBridge1 : q11EdgeS005G028082F02AtanRatio = N3.frac (-1576487861255213837589) (174110785113345855350356) := by simp only [q11EdgeS005G028082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (174110785113345855350356 : Nat) := by decide +kernel
  have hInt3 : (-9955539132 : Int) * 174110785113345855350356 ≤ (-1576487861255213837589 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1576487861255213837589 : Int) * 1099511627776 < ((-9955539132 : Int)+1) * 174110785113345855350356 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G028082F02AtanRatio) = N3.frac (-9955539132) 1099511627776 := root129_rdn_cert (-9955539132 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G028082F02AtanDown = N3.frac (-2488884783) (274877906944) := by simp only [q11EdgeS005G028082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-9955539132 : Int) * 274877906944 = (-2488884783 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G028082F02AtanRatio) = q11EdgeS005G028082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G028082F02AtanUp_exact : rup q11EdgeS005G028082F02AtanRatio = q11EdgeS005G028082F02AtanUp := by
  have hBridge1 : q11EdgeS005G028082F02AtanRatio = N3.frac (-1576487861255213837589) (174110785113345855350356) := by simp only [q11EdgeS005G028082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (174110785113345855350356 : Nat) := by decide +kernel
  have hInt3 : ((-9955539131 : Int)-1) * 174110785113345855350356 < (-1576487861255213837589 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1576487861255213837589 : Int) * 1099511627776 ≤ (-9955539131 : Int) * 174110785113345855350356 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G028082F02AtanRatio) = N3.frac (-9955539131) 1099511627776 := root129_rup_cert (-9955539131 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G028082F02AtanUp = N3.frac (-9955539131) (1099511627776) := by simp only [q11EdgeS005G028082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-9955539131 : Int) * 1099511627776 = (-9955539131 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G028082F02AtanRatio) = q11EdgeS005G028082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G028082F02AtanH0 : Rat := ((12312790459163549986582667402283521862588806159226032233629818400543114217920776601748961965081768848156974087165681 : Rat) / (5 * 2 ^ 380))
def q11EdgeS005G028082F02AtanH1 : Rat := ((162954862352036831572297796691818083607755406388522491097921673450631587681967115512011912973 : Rat) / (15 * 2 ^ 304))
def q11EdgeS005G028082F02AtanH2 : Rat := ((431333887846262656752330407457308260083051022374093411676701054041521 : Rat) / (5 * 2 ^ 228))
def q11EdgeS005G028082F02AtanH3 : Rat := ((5708626758863607004098281757116033942619180981 : Rat) / (7 * 2 ^ 152))
def q11EdgeS005G028082F02AtanH4 : Rat := ((75552795459808192454245 : Rat) / (9 * 2 ^ 76))
def q11EdgeS005G028082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G028082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G028082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G028082F02AtanP1 : Rat := ((6194547463048957089 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G028082F02AtanP2 : Rat := ((38372418271966270391924027210563353921 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G028082F02AtanP3 : Rat := ((237699766257662106174350877350513680313487624281048895969 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G028082F02AtanP4 : Rat := ((1472442484038730892725517423627353825552384990114893599026045748460306074241 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G028082F02AtanP5 : Rat := ((9121114853987624943011044339655333506558446078187552808485049928199773583418519018026857244449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G028082F02AtanP6 : Rat := ((56501178878947200755810478454426068093189968406664268816331119887695442152843925775438789169278457237393784448961 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G028082F02AtanH6_exact : hsum (-q11EdgeS005G028082F02AtanDown ^ 2) 6 0 = q11EdgeS005G028082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G028082F02AtanDown = N3.frac (-2488884783) (274877906944) := by simp only [q11EdgeS005G028082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2488884783 : Int) * (-2488884783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6194547463048957089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G028082F02AtanDown * q11EdgeS005G028082F02AtanDown) = N3.frac (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F02AtanDown ^ 2) = (q11EdgeS005G028082F02AtanDown * q11EdgeS005G028082F02AtanDown) := pow_two q11EdgeS005G028082F02AtanDown
  have hBridge8 : (q11EdgeS005G028082F02AtanDown ^ 2) = N3.frac (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F02AtanDown ^ 2)) = N3.frac (-6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G028082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G028082F02AtanH5_exact : hsum (-q11EdgeS005G028082F02AtanDown ^ 2) 5 1 = q11EdgeS005G028082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G028082F02AtanDown = N3.frac (-2488884783) (274877906944) := by simp only [q11EdgeS005G028082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2488884783 : Int) * (-2488884783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6194547463048957089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G028082F02AtanDown * q11EdgeS005G028082F02AtanDown) = N3.frac (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F02AtanDown ^ 2) = (q11EdgeS005G028082F02AtanDown * q11EdgeS005G028082F02AtanDown) := pow_two q11EdgeS005G028082F02AtanDown
  have hBridge8 : (q11EdgeS005G028082F02AtanDown ^ 2) = N3.frac (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F02AtanDown ^ 2)) = N3.frac (-6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-6194547463048957089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G028082F02AtanDown ^ 2)) * q11EdgeS005G028082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G028082F02AtanDown ^ 2)) * q11EdgeS005G028082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G028082F02AtanDown ^ 2)) * q11EdgeS005G028082F02AtanH6)) = q11EdgeS005G028082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082F02AtanDown ^ 2) 5 0 q11EdgeS005G028082F02AtanH6 q11EdgeS005G028082F02AtanH5 q11EdgeS005G028082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e9ba9d7201025ee8 : q11EdgeS005G028082F02AtanH4 = N3.frac (75552795459808192454245) (((9 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G028082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F02AtanH4_exact : hsum (-q11EdgeS005G028082F02AtanDown ^ 2) 4 2 = q11EdgeS005G028082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G028082F02AtanDown = N3.frac (-2488884783) (274877906944) := by simp only [q11EdgeS005G028082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2488884783 : Int) * (-2488884783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6194547463048957089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G028082F02AtanDown * q11EdgeS005G028082F02AtanDown) = N3.frac (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F02AtanDown ^ 2) = (q11EdgeS005G028082F02AtanDown * q11EdgeS005G028082F02AtanDown) := pow_two q11EdgeS005G028082F02AtanDown
  have hBridge8 : (q11EdgeS005G028082F02AtanDown ^ 2) = N3.frac (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F02AtanDown ^ 2)) = N3.frac (-6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F02AtanH4 = N3.frac (75552795459808192454245) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e9ba9d7201025ee8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-6194547463048957089 : Int) * (1 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (-563140678458996099 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G028082F02AtanDown ^ 2)) * q11EdgeS005G028082F02AtanH5) = N3.frac (-563140678458996099) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 76 : Nat) : Int) + (-563140678458996099 : Int) * 9) * (((9 * 2 ^ 76 : Nat) : Int) : Int) = (75552795459808192454245 : Int) * 9 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G028082F02AtanDown ^ 2)) * q11EdgeS005G028082F02AtanH5)) = N3.frac (75552795459808192454245) (((9 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (75552795459808192454245 : Int) * ((9 * 2 ^ 76 : Nat) : Int) = (75552795459808192454245 : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G028082F02AtanDown ^ 2)) * q11EdgeS005G028082F02AtanH5)) = q11EdgeS005G028082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082F02AtanDown ^ 2) 4 1 q11EdgeS005G028082F02AtanH5 q11EdgeS005G028082F02AtanH4 q11EdgeS005G028082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_68ad68c4e09263c5 : q11EdgeS005G028082F02AtanH3 = N3.frac (5708626758863607004098281757116033942619180981) (((7 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G028082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F02AtanH3_exact : hsum (-q11EdgeS005G028082F02AtanDown ^ 2) 3 3 = q11EdgeS005G028082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G028082F02AtanDown = N3.frac (-2488884783) (274877906944) := by simp only [q11EdgeS005G028082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2488884783 : Int) * (-2488884783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6194547463048957089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G028082F02AtanDown * q11EdgeS005G028082F02AtanDown) = N3.frac (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F02AtanDown ^ 2) = (q11EdgeS005G028082F02AtanDown * q11EdgeS005G028082F02AtanDown) := pow_two q11EdgeS005G028082F02AtanDown
  have hBridge8 : (q11EdgeS005G028082F02AtanDown ^ 2) = N3.frac (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F02AtanDown ^ 2)) = N3.frac (-6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F02AtanH3 = N3.frac (5708626758863607004098281757116033942619180981) (((7 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_68ad68c4e09263c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082F02AtanH4 = N3.frac (75552795459808192454245) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e9ba9d7201025ee8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-6194547463048957089 : Int) * (75552795459808192454245 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (-52001708604645733551731525992371844543645 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082F02AtanDown ^ 2)) * q11EdgeS005G028082F02AtanH4) = N3.frac (-52001708604645733551731525992371844543645) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 152 : Nat) : Int) + (-52001708604645733551731525992371844543645 : Int) * 7) * (((7 * 2 ^ 152 : Nat) : Int) : Int) = (5708626758863607004098281757116033942619180981 : Int) * 7 * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G028082F02AtanDown ^ 2)) * q11EdgeS005G028082F02AtanH4)) = N3.frac (5708626758863607004098281757116033942619180981) (((7 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (5708626758863607004098281757116033942619180981 : Int) * ((7 * 2 ^ 152 : Nat) : Int) = (5708626758863607004098281757116033942619180981 : Int) * ((7 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G028082F02AtanDown ^ 2)) * q11EdgeS005G028082F02AtanH4)) = q11EdgeS005G028082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082F02AtanDown ^ 2) 3 2 q11EdgeS005G028082F02AtanH4 q11EdgeS005G028082F02AtanH3 q11EdgeS005G028082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_632dcb68c4fc6c64 : q11EdgeS005G028082F02AtanH2 = N3.frac (431333887846262656752330407457308260083051022374093411676701054041521) (((5 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G028082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F02AtanH2_exact : hsum (-q11EdgeS005G028082F02AtanDown ^ 2) 2 4 = q11EdgeS005G028082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G028082F02AtanDown = N3.frac (-2488884783) (274877906944) := by simp only [q11EdgeS005G028082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2488884783 : Int) * (-2488884783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6194547463048957089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G028082F02AtanDown * q11EdgeS005G028082F02AtanDown) = N3.frac (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F02AtanDown ^ 2) = (q11EdgeS005G028082F02AtanDown * q11EdgeS005G028082F02AtanDown) := pow_two q11EdgeS005G028082F02AtanDown
  have hBridge8 : (q11EdgeS005G028082F02AtanDown ^ 2) = N3.frac (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F02AtanDown ^ 2)) = N3.frac (-6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F02AtanH2 = N3.frac (431333887846262656752330407457308260083051022374093411676701054041521) (((5 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_632dcb68c4fc6c64
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082F02AtanH3 = N3.frac (5708626758863607004098281757116033942619180981) (((7 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_68ad68c4e09263c5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-6194547463048957089 : Int) * (5708626758863607004098281757116033942619180981 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (-5051765629515992468366787001166139028657677311149604191341989187 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((7 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082F02AtanDown ^ 2)) * q11EdgeS005G028082F02AtanH3) = N3.frac (-5051765629515992468366787001166139028657677311149604191341989187) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((5 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 228 : Nat) : Int) + (-5051765629515992468366787001166139028657677311149604191341989187 : Int) * 5) * (((5 * 2 ^ 228 : Nat) : Int) : Int) = (431333887846262656752330407457308260083051022374093411676701054041521 : Int) * 5 * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G028082F02AtanDown ^ 2)) * q11EdgeS005G028082F02AtanH3)) = N3.frac (431333887846262656752330407457308260083051022374093411676701054041521) (((5 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((5 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt31 : (((5 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt32 : (431333887846262656752330407457308260083051022374093411676701054041521 : Int) * ((5 * 2 ^ 228 : Nat) : Int) = (431333887846262656752330407457308260083051022374093411676701054041521 : Int) * ((5 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G028082F02AtanDown ^ 2)) * q11EdgeS005G028082F02AtanH3)) = q11EdgeS005G028082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082F02AtanDown ^ 2) 2 3 q11EdgeS005G028082F02AtanH3 q11EdgeS005G028082F02AtanH2 q11EdgeS005G028082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8654a98b249c252c : q11EdgeS005G028082F02AtanH1 = N3.frac (162954862352036831572297796691818083607755406388522491097921673450631587681967115512011912973) (((15 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G028082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F02AtanH1_exact : hsum (-q11EdgeS005G028082F02AtanDown ^ 2) 1 5 = q11EdgeS005G028082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G028082F02AtanDown = N3.frac (-2488884783) (274877906944) := by simp only [q11EdgeS005G028082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2488884783 : Int) * (-2488884783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6194547463048957089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G028082F02AtanDown * q11EdgeS005G028082F02AtanDown) = N3.frac (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F02AtanDown ^ 2) = (q11EdgeS005G028082F02AtanDown * q11EdgeS005G028082F02AtanDown) := pow_two q11EdgeS005G028082F02AtanDown
  have hBridge8 : (q11EdgeS005G028082F02AtanDown ^ 2) = N3.frac (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F02AtanDown ^ 2)) = N3.frac (-6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F02AtanH1 = N3.frac (162954862352036831572297796691818083607755406388522491097921673450631587681967115512011912973) (((15 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8654a98b249c252c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082F02AtanH2 = N3.frac (431333887846262656752330407457308260083051022374093411676701054041521) (((5 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_632dcb68c4fc6c64
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((5 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt22 : (((5 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt23 : (-6194547463048957089 : Int) * (431333887846262656752330407457308260083051022374093411676701054041521 : Int) * (((5 * 2 ^ 304 : Nat) : Int) : Int) = (-2671918240685109725952793644056425454021701584136317656520832572972099699940327553292369 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((5 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082F02AtanDown ^ 2)) * q11EdgeS005G028082F02AtanH2) = N3.frac (-2671918240685109725952793644056425454021701584136317656520832572972099699940327553292369) (((5 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((5 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt27 : (((15 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt28 : ((1 : Int) * ((5 * 2 ^ 304 : Nat) : Int) + (-2671918240685109725952793644056425454021701584136317656520832572972099699940327553292369 : Int) * 3) * (((15 * 2 ^ 304 : Nat) : Int) : Int) = (162954862352036831572297796691818083607755406388522491097921673450631587681967115512011912973 : Int) * 3 * ((5 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G028082F02AtanDown ^ 2)) * q11EdgeS005G028082F02AtanH2)) = N3.frac (162954862352036831572297796691818083607755406388522491097921673450631587681967115512011912973) (((15 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((15 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt31 : (((15 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt32 : (162954862352036831572297796691818083607755406388522491097921673450631587681967115512011912973 : Int) * ((15 * 2 ^ 304 : Nat) : Int) = (162954862352036831572297796691818083607755406388522491097921673450631587681967115512011912973 : Int) * ((15 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G028082F02AtanDown ^ 2)) * q11EdgeS005G028082F02AtanH2)) = q11EdgeS005G028082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082F02AtanDown ^ 2) 1 4 q11EdgeS005G028082F02AtanH2 q11EdgeS005G028082F02AtanH1 q11EdgeS005G028082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fb82d47b0c5fe805 : q11EdgeS005G028082F02AtanH0 = N3.frac (12312790459163549986582667402283521862588806159226032233629818400543114217920776601748961965081768848156974087165681) (((5 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G028082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F02AtanH0_exact : hsum (-q11EdgeS005G028082F02AtanDown ^ 2) 0 6 = q11EdgeS005G028082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G028082F02AtanDown = N3.frac (-2488884783) (274877906944) := by simp only [q11EdgeS005G028082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2488884783 : Int) * (-2488884783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6194547463048957089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G028082F02AtanDown * q11EdgeS005G028082F02AtanDown) = N3.frac (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F02AtanDown ^ 2) = (q11EdgeS005G028082F02AtanDown * q11EdgeS005G028082F02AtanDown) := pow_two q11EdgeS005G028082F02AtanDown
  have hBridge8 : (q11EdgeS005G028082F02AtanDown ^ 2) = N3.frac (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F02AtanDown ^ 2)) = N3.frac (-6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F02AtanH0 = N3.frac (12312790459163549986582667402283521862588806159226032233629818400543114217920776601748961965081768848156974087165681) (((5 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_fb82d47b0c5fe805
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082F02AtanH1 = N3.frac (162954862352036831572297796691818083607755406388522491097921673450631587681967115512011912973) (((15 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8654a98b249c252c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((15 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt22 : (((5 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt23 : (-6194547463048957089 : Int) * (162954862352036831572297796691818083607755406388522491097921673450631587681967115512011912973 : Int) * (((5 * 2 ^ 380 : Nat) : Int) : Int) = (-336477209724767254532629011357451498612362794419850104023288283673835672101714317996239569767289595097159805199 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((15 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082F02AtanDown ^ 2)) * q11EdgeS005G028082F02AtanH1) = N3.frac (-336477209724767254532629011357451498612362794419850104023288283673835672101714317996239569767289595097159805199) (((5 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((5 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt27 : (((5 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt28 : ((1 : Int) * ((5 * 2 ^ 380 : Nat) : Int) + (-336477209724767254532629011357451498612362794419850104023288283673835672101714317996239569767289595097159805199 : Int) * 1) * (((5 * 2 ^ 380 : Nat) : Int) : Int) = (12312790459163549986582667402283521862588806159226032233629818400543114217920776601748961965081768848156974087165681 : Int) * 1 * ((5 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G028082F02AtanDown ^ 2)) * q11EdgeS005G028082F02AtanH1)) = N3.frac (12312790459163549986582667402283521862588806159226032233629818400543114217920776601748961965081768848156974087165681) (((5 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((5 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt31 : (((5 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt32 : (12312790459163549986582667402283521862588806159226032233629818400543114217920776601748961965081768848156974087165681 : Int) * ((5 * 2 ^ 380 : Nat) : Int) = (12312790459163549986582667402283521862588806159226032233629818400543114217920776601748961965081768848156974087165681 : Int) * ((5 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G028082F02AtanDown ^ 2)) * q11EdgeS005G028082F02AtanH1)) = q11EdgeS005G028082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082F02AtanDown ^ 2) 0 5 q11EdgeS005G028082F02AtanH1 q11EdgeS005G028082F02AtanH0 q11EdgeS005G028082F02AtanH1_exact hBridge33
theorem q11EdgeS005G028082F02AtanP0_exact : (q11EdgeS005G028082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G028082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G028082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G028082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fdeb5bb7c5121cba : q11EdgeS005G028082F02AtanP1 = N3.frac (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G028082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F02AtanP1_exact : (q11EdgeS005G028082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G028082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G028082F02AtanP1 = N3.frac (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fdeb5bb7c5121cba
  have hBridge2 : q11EdgeS005G028082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F02AtanDown = N3.frac (-2488884783) (274877906944) := by simp only [q11EdgeS005G028082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2488884783 : Int) * (-2488884783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6194547463048957089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G028082F02AtanDown * q11EdgeS005G028082F02AtanDown) = N3.frac (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F02AtanDown ^ 2) = (q11EdgeS005G028082F02AtanDown * q11EdgeS005G028082F02AtanDown) := pow_two q11EdgeS005G028082F02AtanDown
  have hBridge10 : (q11EdgeS005G028082F02AtanDown ^ 2) = N3.frac (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6194547463048957089 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6194547463048957089 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082F02AtanP0 * (q11EdgeS005G028082F02AtanDown ^ 2)) = N3.frac (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6194547463048957089 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (6194547463048957089 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082F02AtanP0 * (q11EdgeS005G028082F02AtanDown ^ 2)) = q11EdgeS005G028082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F02AtanDown ^ 2) 0 q11EdgeS005G028082F02AtanP0 q11EdgeS005G028082F02AtanP1 q11EdgeS005G028082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ab6a8d2e48f904ff : q11EdgeS005G028082F02AtanP2 = N3.frac (38372418271966270391924027210563353921) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G028082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F02AtanP2_exact : (q11EdgeS005G028082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G028082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G028082F02AtanP2 = N3.frac (38372418271966270391924027210563353921) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ab6a8d2e48f904ff
  have hBridge2 : q11EdgeS005G028082F02AtanP1 = N3.frac (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fdeb5bb7c5121cba
  have hBridge3 : q11EdgeS005G028082F02AtanDown = N3.frac (-2488884783) (274877906944) := by simp only [q11EdgeS005G028082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2488884783 : Int) * (-2488884783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6194547463048957089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G028082F02AtanDown * q11EdgeS005G028082F02AtanDown) = N3.frac (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F02AtanDown ^ 2) = (q11EdgeS005G028082F02AtanDown * q11EdgeS005G028082F02AtanDown) := pow_two q11EdgeS005G028082F02AtanDown
  have hBridge10 : (q11EdgeS005G028082F02AtanDown ^ 2) = N3.frac (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6194547463048957089 : Int) * (6194547463048957089 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (38372418271966270391924027210563353921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082F02AtanP1 * (q11EdgeS005G028082F02AtanDown ^ 2)) = N3.frac (38372418271966270391924027210563353921) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38372418271966270391924027210563353921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (38372418271966270391924027210563353921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082F02AtanP1 * (q11EdgeS005G028082F02AtanDown ^ 2)) = q11EdgeS005G028082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F02AtanDown ^ 2) 1 q11EdgeS005G028082F02AtanP1 q11EdgeS005G028082F02AtanP2 q11EdgeS005G028082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e3a39513f174afed : q11EdgeS005G028082F02AtanP3 = N3.frac (237699766257662106174350877350513680313487624281048895969) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G028082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F02AtanP3_exact : (q11EdgeS005G028082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G028082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G028082F02AtanP3 = N3.frac (237699766257662106174350877350513680313487624281048895969) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e3a39513f174afed
  have hBridge2 : q11EdgeS005G028082F02AtanP2 = N3.frac (38372418271966270391924027210563353921) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ab6a8d2e48f904ff
  have hBridge3 : q11EdgeS005G028082F02AtanDown = N3.frac (-2488884783) (274877906944) := by simp only [q11EdgeS005G028082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2488884783 : Int) * (-2488884783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6194547463048957089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G028082F02AtanDown * q11EdgeS005G028082F02AtanDown) = N3.frac (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F02AtanDown ^ 2) = (q11EdgeS005G028082F02AtanDown * q11EdgeS005G028082F02AtanDown) := pow_two q11EdgeS005G028082F02AtanDown
  have hBridge10 : (q11EdgeS005G028082F02AtanDown ^ 2) = N3.frac (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38372418271966270391924027210563353921 : Int) * (6194547463048957089 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (237699766257662106174350877350513680313487624281048895969 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082F02AtanP2 * (q11EdgeS005G028082F02AtanDown ^ 2)) = N3.frac (237699766257662106174350877350513680313487624281048895969) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (237699766257662106174350877350513680313487624281048895969 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (237699766257662106174350877350513680313487624281048895969 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082F02AtanP2 * (q11EdgeS005G028082F02AtanDown ^ 2)) = q11EdgeS005G028082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F02AtanDown ^ 2) 2 q11EdgeS005G028082F02AtanP2 q11EdgeS005G028082F02AtanP3 q11EdgeS005G028082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c76632eec5f8afba : q11EdgeS005G028082F02AtanP4 = N3.frac (1472442484038730892725517423627353825552384990114893599026045748460306074241) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G028082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F02AtanP4_exact : (q11EdgeS005G028082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G028082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G028082F02AtanP4 = N3.frac (1472442484038730892725517423627353825552384990114893599026045748460306074241) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c76632eec5f8afba
  have hBridge2 : q11EdgeS005G028082F02AtanP3 = N3.frac (237699766257662106174350877350513680313487624281048895969) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e3a39513f174afed
  have hBridge3 : q11EdgeS005G028082F02AtanDown = N3.frac (-2488884783) (274877906944) := by simp only [q11EdgeS005G028082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2488884783 : Int) * (-2488884783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6194547463048957089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G028082F02AtanDown * q11EdgeS005G028082F02AtanDown) = N3.frac (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F02AtanDown ^ 2) = (q11EdgeS005G028082F02AtanDown * q11EdgeS005G028082F02AtanDown) := pow_two q11EdgeS005G028082F02AtanDown
  have hBridge10 : (q11EdgeS005G028082F02AtanDown ^ 2) = N3.frac (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (237699766257662106174350877350513680313487624281048895969 : Int) * (6194547463048957089 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1472442484038730892725517423627353825552384990114893599026045748460306074241 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082F02AtanP3 * (q11EdgeS005G028082F02AtanDown ^ 2)) = N3.frac (1472442484038730892725517423627353825552384990114893599026045748460306074241) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1472442484038730892725517423627353825552384990114893599026045748460306074241 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1472442484038730892725517423627353825552384990114893599026045748460306074241 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082F02AtanP3 * (q11EdgeS005G028082F02AtanDown ^ 2)) = q11EdgeS005G028082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F02AtanDown ^ 2) 3 q11EdgeS005G028082F02AtanP3 q11EdgeS005G028082F02AtanP4 q11EdgeS005G028082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_86334b7957e719d5 : q11EdgeS005G028082F02AtanP5 = N3.frac (9121114853987624943011044339655333506558446078187552808485049928199773583418519018026857244449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G028082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F02AtanP5_exact : (q11EdgeS005G028082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G028082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G028082F02AtanP5 = N3.frac (9121114853987624943011044339655333506558446078187552808485049928199773583418519018026857244449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_86334b7957e719d5
  have hBridge2 : q11EdgeS005G028082F02AtanP4 = N3.frac (1472442484038730892725517423627353825552384990114893599026045748460306074241) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c76632eec5f8afba
  have hBridge3 : q11EdgeS005G028082F02AtanDown = N3.frac (-2488884783) (274877906944) := by simp only [q11EdgeS005G028082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2488884783 : Int) * (-2488884783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6194547463048957089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G028082F02AtanDown * q11EdgeS005G028082F02AtanDown) = N3.frac (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F02AtanDown ^ 2) = (q11EdgeS005G028082F02AtanDown * q11EdgeS005G028082F02AtanDown) := pow_two q11EdgeS005G028082F02AtanDown
  have hBridge10 : (q11EdgeS005G028082F02AtanDown ^ 2) = N3.frac (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1472442484038730892725517423627353825552384990114893599026045748460306074241 : Int) * (6194547463048957089 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (9121114853987624943011044339655333506558446078187552808485049928199773583418519018026857244449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082F02AtanP4 * (q11EdgeS005G028082F02AtanDown ^ 2)) = N3.frac (9121114853987624943011044339655333506558446078187552808485049928199773583418519018026857244449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9121114853987624943011044339655333506558446078187552808485049928199773583418519018026857244449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (9121114853987624943011044339655333506558446078187552808485049928199773583418519018026857244449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082F02AtanP4 * (q11EdgeS005G028082F02AtanDown ^ 2)) = q11EdgeS005G028082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F02AtanDown ^ 2) 4 q11EdgeS005G028082F02AtanP4 q11EdgeS005G028082F02AtanP5 q11EdgeS005G028082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_09061ae60afc77a6 : q11EdgeS005G028082F02AtanP6 = N3.frac (56501178878947200755810478454426068093189968406664268816331119887695442152843925775438789169278457237393784448961) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G028082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F02AtanP6_exact : (q11EdgeS005G028082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G028082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G028082F02AtanP6 = N3.frac (56501178878947200755810478454426068093189968406664268816331119887695442152843925775438789169278457237393784448961) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_09061ae60afc77a6
  have hBridge2 : q11EdgeS005G028082F02AtanP5 = N3.frac (9121114853987624943011044339655333506558446078187552808485049928199773583418519018026857244449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_86334b7957e719d5
  have hBridge3 : q11EdgeS005G028082F02AtanDown = N3.frac (-2488884783) (274877906944) := by simp only [q11EdgeS005G028082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2488884783 : Int) * (-2488884783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6194547463048957089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G028082F02AtanDown * q11EdgeS005G028082F02AtanDown) = N3.frac (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F02AtanDown ^ 2) = (q11EdgeS005G028082F02AtanDown * q11EdgeS005G028082F02AtanDown) := pow_two q11EdgeS005G028082F02AtanDown
  have hBridge10 : (q11EdgeS005G028082F02AtanDown ^ 2) = N3.frac (6194547463048957089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9121114853987624943011044339655333506558446078187552808485049928199773583418519018026857244449 : Int) * (6194547463048957089 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (56501178878947200755810478454426068093189968406664268816331119887695442152843925775438789169278457237393784448961 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082F02AtanP5 * (q11EdgeS005G028082F02AtanDown ^ 2)) = N3.frac (56501178878947200755810478454426068093189968406664268816331119887695442152843925775438789169278457237393784448961) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56501178878947200755810478454426068093189968406664268816331119887695442152843925775438789169278457237393784448961 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (56501178878947200755810478454426068093189968406664268816331119887695442152843925775438789169278457237393784448961 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082F02AtanP5 * (q11EdgeS005G028082F02AtanDown ^ 2)) = q11EdgeS005G028082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F02AtanDown ^ 2) 5 q11EdgeS005G028082F02AtanP5 q11EdgeS005G028082F02AtanP6 q11EdgeS005G028082F02AtanP5_exact hBridge19
def q11EdgeS005G028082F02AtanSeries : QI := ⟨((-30101234277409508666736442210558670200403971551368117939958729448527089592208769868366145456538348936626412694655042440789638786882466046108175553579 : Rat) / (65 * 2 ^ 494)), ((-30101234274385859573666716139624239825863002472628983307795487561132707407642765961934948317162845038957085897211495237283938408022875165322407979989 : Rat) / (65 * 2 ^ 494))⟩
def q11EdgeS005G028082F02AtanShifted : QI := ⟨((74800441536581131853303349401256788095817217919013257402717495170676518421634413590955065952922336045267385722417233552662889495863551876885423340062229612022493637 : Rat) / (6198883056640625 * 2 ^ 494)), ((74800441536869489502126019455046257676277314340295090613672475643567311033538933577858873489364377355317965668218066303242574607480992794379552532981849144096427579 : Rat) / (6198883056640625 * 2 ^ 494))⟩
def q11EdgeS005G028082F02AtanPositive : QI := ⟨((423224597745767255519781620165951914188575463938521364367291412778337186861882075736334780444132827042661546905916494209063219721093417613519360594765749179535618501 : Rat) / (6198883056640625 * 2 ^ 494)), ((423224597746055613170189553155448723574034027703057539842884353245550035136332261366798347066694280581679469794679256476247504446170947831702584462835007293991652923 : Rat) / (6198883056640625 * 2 ^ 494))⟩
def q11EdgeS005G028082F02AtanValue : QI := ⟨((91731700287 : Rat) / 68719476736), ((733853602297 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5621c7fddf753f79 : q11EdgeS005G028082F02AtanSeries.lo = N3.frac (-30101234277409508666736442210558670200403971551368117939958729448527089592208769868366145456538348936626412694655042440789638786882466046108175553579) (((65 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G028082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b4061864e09cee34 : q11EdgeS005G028082F02AtanSeries.hi = N3.frac (-30101234274385859573666716139624239825863002472628983307795487561132707407642765961934948317162845038957085897211495237283938408022875165322407979989) (((65 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G028082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F02AtanSeries_exact : atser q11EdgeS005G028082F02AtanRatio = q11EdgeS005G028082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G028082F02AtanRatio q11EdgeS005G028082F02AtanDown q11EdgeS005G028082F02AtanUp q11EdgeS005G028082F02AtanH0 q11EdgeS005G028082F02AtanP6 q11EdgeS005G028082F02AtanSeries
    q11EdgeS005G028082F02AtanDown_exact q11EdgeS005G028082F02AtanUp_exact q11EdgeS005G028082F02AtanH0_exact q11EdgeS005G028082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082F02AtanDown = N3.frac (-2488884783) (274877906944) := by simp only [q11EdgeS005G028082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082F02AtanUp = N3.frac (-9955539131) (1099511627776) := by simp only [q11EdgeS005G028082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G028082F02AtanH0 = N3.frac (12312790459163549986582667402283521862588806159226032233629818400543114217920776601748961965081768848156974087165681) (((5 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_fb82d47b0c5fe805
  have hBridge7 : q11EdgeS005G028082F02AtanP6 = N3.frac (56501178878947200755810478454426068093189968406664268816331119887695442152843925775438789169278457237393784448961) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_09061ae60afc77a6
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-2488884783 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G028082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((5 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt14 : (((5 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt15 : (-2488884783 : Int) * (12312790459163549986582667402283521862588806159226032233629818400543114217920776601748961965081768848156974087165681 : Int) * (((5 * 2 ^ 418 : Nat) : Int) : Int) = (-30645116810079742469865455069093597015445096635834346683748755872165155912413966783635442620937791836901330400871979040732223 : Int) * 274877906944 * ((5 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G028082F02AtanDown * q11EdgeS005G028082F02AtanH0) = N3.frac (-30645116810079742469865455069093597015445096635834346683748755872165155912413966783635442620937791836901330400871979040732223) (((5 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G028082F02AtanDown) = N3.frac (2488884783) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-2488884783) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (2488884783 : Int) * (56501178878947200755810478454426068093189968406664268816331119887695442152843925775438789169278457237393784448961 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (140624924333372687021582798657170399875662338295597454446787946177833854912670007036471077511362363307865608693801073060463 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G028082F02AtanDown) * q11EdgeS005G028082F02AtanP6) = N3.frac (140624924333372687021582798657170399875662338295597454446787946177833854912670007036471077511362363307865608693801073060463) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (140624924333372687021582798657170399875662338295597454446787946177833854912670007036471077511362363307865608693801073060463 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (140624924333372687021582798657170399875662338295597454446787946177833854912670007036471077511362363307865608693801073060463 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G028082F02AtanDown) * q11EdgeS005G028082F02AtanP6) / (13 : Rat)) = N3.frac (140624924333372687021582798657170399875662338295597454446787946177833854912670007036471077511362363307865608693801073060463) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((5 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt33 : ((-30645116810079742469865455069093597015445096635834346683748755872165155912413966783635442620937791836901330400871979040732223 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (140624924333372687021582798657170399875662338295597454446787946177833854912670007036471077511362363307865608693801073060463 : Int) * ((5 * 2 ^ 418 : Nat) : Int)) * (((65 * 2 ^ 494 : Nat) : Int) : Int) = (-30101234277409508666736442210558670200403971551368117939958729448527089592208769868366145456538348936626412694655042440789638786882466046108175553579 : Int) * ((5 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G028082F02AtanDown * q11EdgeS005G028082F02AtanH0) - (((-q11EdgeS005G028082F02AtanDown) * q11EdgeS005G028082F02AtanP6) / (13 : Rat))) = N3.frac (-30101234277409508666736442210558670200403971551368117939958729448527089592208769868366145456538348936626412694655042440789638786882466046108175553579) (((65 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((5 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt38 : ((-30645116810079742469865455069093597015445096635834346683748755872165155912413966783635442620937791836901330400871979040732223 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (140624924333372687021582798657170399875662338295597454446787946177833854912670007036471077511362363307865608693801073060463 : Int) * ((5 * 2 ^ 418 : Nat) : Int)) * (((65 * 2 ^ 494 : Nat) : Int) : Int) = (-30101234277409508666736440804309426866677101335540131368254730691903706636234225400486683678199799809926342329944267327166005708226379108097444948949 : Int) * ((5 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G028082F02AtanDown * q11EdgeS005G028082F02AtanH0) + (((-q11EdgeS005G028082F02AtanDown) * q11EdgeS005G028082F02AtanP6) / (13 : Rat))) = N3.frac (-30101234277409508666736440804309426866677101335540131368254730691903706636234225400486683678199799809926342329944267327166005708226379108097444948949) (((65 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-9955539131 : Int) * 274877906944 - (-2488884783 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G028082F02AtanUp - q11EdgeS005G028082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt48 : ((-30101234277409508666736440804309426866677101335540131368254730691903706636234225400486683678199799809926342329944267327166005708226379108097444948949 : Int) * 1099511627776 + (1 : Int) * ((65 * 2 ^ 494 : Nat) : Int)) * (((65 * 2 ^ 494 : Nat) : Int) : Int) = (-30101234274385859573666716139624239825863002472628983307795487561132707407642765961934948317162845038957085897211495237283938408022875165322407979989 : Int) * ((65 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G028082F02AtanDown * q11EdgeS005G028082F02AtanH0) + (((-q11EdgeS005G028082F02AtanDown) * q11EdgeS005G028082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G028082F02AtanUp - q11EdgeS005G028082F02AtanDown)) = N3.frac (-30101234274385859573666716139624239825863002472628983307795487561132707407642765961934948317162845038957085897211495237283938408022875165322407979989) (((65 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G028082F02AtanSeries.lo = N3.frac (-30101234277409508666736442210558670200403971551368117939958729448527089592208769868366145456538348936626412694655042440789638786882466046108175553579) (((65 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5621c7fddf753f79
  have hBridge53 : q11EdgeS005G028082F02AtanSeries.hi = N3.frac (-30101234274385859573666716139624239825863002472628983307795487561132707407642765961934948317162845038957085897211495237283938408022875165322407979989) (((65 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b4061864e09cee34
  have hInt54 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt55 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt56 : (-30101234277409508666736442210558670200403971551368117939958729448527089592208769868366145456538348936626412694655042440789638786882466046108175553579 : Int) * ((65 * 2 ^ 494 : Nat) : Int) = (-30101234277409508666736442210558670200403971551368117939958729448527089592208769868366145456538348936626412694655042440789638786882466046108175553579 : Int) * ((65 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G028082F02AtanDown * q11EdgeS005G028082F02AtanH0) - (((-q11EdgeS005G028082F02AtanDown) * q11EdgeS005G028082F02AtanP6) / (13 : Rat))) = q11EdgeS005G028082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt59 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt60 : (-30101234274385859573666716139624239825863002472628983307795487561132707407642765961934948317162845038957085897211495237283938408022875165322407979989 : Int) * ((65 * 2 ^ 494 : Nat) : Int) = (-30101234274385859573666716139624239825863002472628983307795487561132707407642765961934948317162845038957085897211495237283938408022875165322407979989 : Int) * ((65 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G028082F02AtanDown * q11EdgeS005G028082F02AtanH0) + (((-q11EdgeS005G028082F02AtanDown) * q11EdgeS005G028082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G028082F02AtanUp - q11EdgeS005G028082F02AtanDown)) = q11EdgeS005G028082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_abbd8549550140cc : q11EdgeS005G028082F02AtanShifted.lo = N3.frac (74800441536581131853303349401256788095817217919013257402717495170676518421634413590955065952922336045267385722417233552662889495863551876885423340062229612022493637) (((6198883056640625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G028082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_becb331f9a8dd4c1 : q11EdgeS005G028082F02AtanShifted.hi = N3.frac (74800441536869489502126019455046257676277314340295090613672475643567311033538933577858873489364377355317965668218066303242574607480992794379552532981849144096427579) (((6198883056640625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G028082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F02AtanShifted_exact : atanS q11EdgeS005G028082F02AtanReduced = q11EdgeS005G028082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G028082F02AtanReduced q11EdgeS005G028082F02AtanRatio q11EdgeS005G028082F02AtanIndex q11EdgeS005G028082F02AtanSeries q11EdgeS005G028082F02AtanShifted
    q11EdgeS005G028082F02AtanIndex_exact q11EdgeS005G028082F02AtanRatio_exact q11EdgeS005G028082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G028082F02AtanSeries.lo = N3.frac (-30101234277409508666736442210558670200403971551368117939958729448527089592208769868366145456538348936626412694655042440789638786882466046108175553579) (((65 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5621c7fddf753f79
  have hBridge9 : q11EdgeS005G028082F02AtanSeries.hi = N3.frac (-30101234274385859573666716139624239825863002472628983307795487561132707407642765961934948317162845038957085897211495237283938408022875165322407979989) (((65 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b4061864e09cee34
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt12 : (((6198883056640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt13 : ((244978663126864154172 : Int) * ((65 * 2 ^ 494 : Nat) : Int) + (-30101234277409508666736442210558670200403971551368117939958729448527089592208769868366145456538348936626412694655042440789638786882466046108175553579 : Int) * 1000000000000000000000) * (((6198883056640625 * 2 ^ 494 : Nat) : Int) : Int) = (74800441536581131853303349401256788095817217919013257402717495170676518421634413590955065952922336045267385722417233552662889495863551876885423340062229612022493637 : Int) * 1000000000000000000000 * ((65 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G028082F02AtanSeries.lo) = N3.frac (74800441536581131853303349401256788095817217919013257402717495170676518421634413590955065952922336045267385722417233552662889495863551876885423340062229612022493637) (((6198883056640625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt17 : (((6198883056640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt18 : ((244978663126864154174 : Int) * ((65 * 2 ^ 494 : Nat) : Int) + (-30101234274385859573666716139624239825863002472628983307795487561132707407642765961934948317162845038957085897211495237283938408022875165322407979989 : Int) * 1000000000000000000000) * (((6198883056640625 * 2 ^ 494 : Nat) : Int) : Int) = (74800441536869489502126019455046257676277314340295090613672475643567311033538933577858873489364377355317965668218066303242574607480992794379552532981849144096427579 : Int) * 1000000000000000000000 * ((65 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G028082F02AtanSeries.hi) = N3.frac (74800441536869489502126019455046257676277314340295090613672475643567311033538933577858873489364377355317965668218066303242574607480992794379552532981849144096427579) (((6198883056640625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G028082F02AtanShifted.lo = N3.frac (74800441536581131853303349401256788095817217919013257402717495170676518421634413590955065952922336045267385722417233552662889495863551876885423340062229612022493637) (((6198883056640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_abbd8549550140cc
  have hBridge21 : q11EdgeS005G028082F02AtanShifted.hi = N3.frac (74800441536869489502126019455046257676277314340295090613672475643567311033538933577858873489364377355317965668218066303242574607480992794379552532981849144096427579) (((6198883056640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_becb331f9a8dd4c1
  have hInt22 : (((6198883056640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt23 : (((6198883056640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt24 : (74800441536581131853303349401256788095817217919013257402717495170676518421634413590955065952922336045267385722417233552662889495863551876885423340062229612022493637 : Int) * ((6198883056640625 * 2 ^ 494 : Nat) : Int) = (74800441536581131853303349401256788095817217919013257402717495170676518421634413590955065952922336045267385722417233552662889495863551876885423340062229612022493637 : Int) * ((6198883056640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G028082F02AtanSeries.lo) = q11EdgeS005G028082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((6198883056640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt27 : (((6198883056640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt28 : (74800441536869489502126019455046257676277314340295090613672475643567311033538933577858873489364377355317965668218066303242574607480992794379552532981849144096427579 : Int) * ((6198883056640625 * 2 ^ 494 : Nat) : Int) = (74800441536869489502126019455046257676277314340295090613672475643567311033538933577858873489364377355317965668218066303242574607480992794379552532981849144096427579 : Int) * ((6198883056640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G028082F02AtanSeries.hi) = q11EdgeS005G028082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G028082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7dcc42c870acd131 : q11EdgeS005G028082F02AtanPositive.lo = N3.frac (423224597745767255519781620165951914188575463938521364367291412778337186861882075736334780444132827042661546905916494209063219721093417613519360594765749179535618501) (((6198883056640625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G028082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8b9de5a805e50535 : q11EdgeS005G028082F02AtanPositive.hi = N3.frac (423224597746055613170189553155448723574034027703057539842884353245550035136332261366798347066694280581679469794679256476247504446170947831702584462835007293991652923) (((6198883056640625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G028082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F02AtanPositive_exact : atanP q11EdgeS005G028082F02AtanMagnitude = q11EdgeS005G028082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G028082F02AtanMagnitude q11EdgeS005G028082F02AtanReduced q11EdgeS005G028082F02AtanShifted q11EdgeS005G028082F02AtanPositive
    q11EdgeS005G028082F02AtanReduced_exact q11EdgeS005G028082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082F02AtanMagnitude = N3.frac (41059978136155213837589) (9870872568725000000000) := by simp only [q11EdgeS005G028082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 9870872568725000000000 < (41059978136155213837589 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G028082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G028082F02AtanShifted.lo = N3.frac (74800441536581131853303349401256788095817217919013257402717495170676518421634413590955065952922336045267385722417233552662889495863551876885423340062229612022493637) (((6198883056640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_abbd8549550140cc
  have hBridge24 : q11EdgeS005G028082F02AtanShifted.hi = N3.frac (74800441536869489502126019455046257676277314340295090613672475643567311033538933577858873489364377355317965668218066303242574607480992794379552532981849144096427579) (((6198883056640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_becb331f9a8dd4c1
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((6198883056640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt32 : (((6198883056640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt33 : ((157079632679489661923 : Int) * ((6198883056640625 * 2 ^ 494 : Nat) : Int) - (74800441536869489502126019455046257676277314340295090613672475643567311033538933577858873489364377355317965668218066303242574607480992794379552532981849144096427579 : Int) * 100000000000000000000) * (((6198883056640625 * 2 ^ 494 : Nat) : Int) : Int) = (423224597745767255519781620165951914188575463938521364367291412778337186861882075736334780444132827042661546905916494209063219721093417613519360594765749179535618501 : Int) * 100000000000000000000 * ((6198883056640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G028082F02AtanShifted.hi) = N3.frac (423224597745767255519781620165951914188575463938521364367291412778337186861882075736334780444132827042661546905916494209063219721093417613519360594765749179535618501) (((6198883056640625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((6198883056640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt42 : (((6198883056640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt43 : ((314159265358979323847 : Int) * ((6198883056640625 * 2 ^ 494 : Nat) : Int) - (74800441536581131853303349401256788095817217919013257402717495170676518421634413590955065952922336045267385722417233552662889495863551876885423340062229612022493637 : Int) * 200000000000000000000) * (((6198883056640625 * 2 ^ 494 : Nat) : Int) : Int) = (423224597746055613170189553155448723574034027703057539842884353245550035136332261366798347066694280581679469794679256476247504446170947831702584462835007293991652923 : Int) * 200000000000000000000 * ((6198883056640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G028082F02AtanShifted.lo) = N3.frac (423224597746055613170189553155448723574034027703057539842884353245550035136332261366798347066694280581679469794679256476247504446170947831702584462835007293991652923) (((6198883056640625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G028082F02AtanPositive.lo = N3.frac (423224597745767255519781620165951914188575463938521364367291412778337186861882075736334780444132827042661546905916494209063219721093417613519360594765749179535618501) (((6198883056640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7dcc42c870acd131
  have hBridge46 : q11EdgeS005G028082F02AtanPositive.hi = N3.frac (423224597746055613170189553155448723574034027703057539842884353245550035136332261366798347066694280581679469794679256476247504446170947831702584462835007293991652923) (((6198883056640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8b9de5a805e50535
  have hInt47 : (((6198883056640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt48 : (((6198883056640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt49 : (423224597745767255519781620165951914188575463938521364367291412778337186861882075736334780444132827042661546905916494209063219721093417613519360594765749179535618501 : Int) * ((6198883056640625 * 2 ^ 494 : Nat) : Int) = (423224597745767255519781620165951914188575463938521364367291412778337186861882075736334780444132827042661546905916494209063219721093417613519360594765749179535618501 : Int) * ((6198883056640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G028082F02AtanShifted.hi) = q11EdgeS005G028082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((6198883056640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt52 : (((6198883056640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt53 : (423224597746055613170189553155448723574034027703057539842884353245550035136332261366798347066694280581679469794679256476247504446170947831702584462835007293991652923 : Int) * ((6198883056640625 * 2 ^ 494 : Nat) : Int) = (423224597746055613170189553155448723574034027703057539842884353245550035136332261366798347066694280581679469794679256476247504446170947831702584462835007293991652923 : Int) * ((6198883056640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G028082F02AtanShifted.lo) = q11EdgeS005G028082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G028082F02AtanValue_exact : atanI q11EdgeS005G028082F02AtanArgument = q11EdgeS005G028082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G028082F02AtanArgument q11EdgeS005G028082F02AtanMagnitude q11EdgeS005G028082F02AtanPositive q11EdgeS005G028082F02AtanValue
    q11EdgeS005G028082F02AtanMagnitude_exact q11EdgeS005G028082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082F02AtanArgument = N3.frac (41059978136155213837589) (9870872568725000000000) := by simp only [q11EdgeS005G028082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 9870872568725000000000 ≤ (41059978136155213837589 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G028082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082F02AtanPositive.lo = N3.frac (423224597745767255519781620165951914188575463938521364367291412778337186861882075736334780444132827042661546905916494209063219721093417613519360594765749179535618501) (((6198883056640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7dcc42c870acd131
  have hBridge10 : q11EdgeS005G028082F02AtanPositive.hi = N3.frac (423224597746055613170189553155448723574034027703057539842884353245550035136332261366798347066694280581679469794679256476247504446170947831702584462835007293991652923) (((6198883056640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8b9de5a805e50535
  have hInt11 : 0 < ((6198883056640625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 6198883056640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt12 : (1467707204592 : Int) * ((6198883056640625 * 2 ^ 494 : Nat) : Int) ≤ (423224597745767255519781620165951914188575463938521364367291412778337186861882075736334780444132827042661546905916494209063219721093417613519360594765749179535618501 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 225950248405031514266013762547887338467511596848306345058511759241620043063416699721642591579320425784140018318521375009293713371142248029319553803344365805451083776 rfl
  have hInt13 : (423224597745767255519781620165951914188575463938521364367291412778337186861882075736334780444132827042661546905916494209063219721093417613519360594765749179535618501 : Int) * 1099511627776 < ((1467707204592 : Int)+1) * ((6198883056640625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 91102338736436446733679706102981114460080402016104787450621369470331774160465746071825997013065477536779904373496485128525221658785468447100542196655634194548916223 rfl
  have hBridge14 : (rdn q11EdgeS005G028082F02AtanPositive.lo) = N3.frac (1467707204592) 1099511627776 := root129_rdn_cert (1467707204592 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((6198883056640625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 6198883056640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt16 : ((1467707204594 : Int)-1) * ((6198883056640625 * 2 ^ 494 : Nat) : Int) < (423224597746055613170189553155448723574034027703057539842884353245550035136332261366798347066694280581679469794679256476247504446170947831702584462835007293991652923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 225950250845252704971487092460958554484180276790660144428839394631704619815895204563340390265126846325213014712408641107722676337679440149144517533595289924558389247 rfl
  have hInt17 : (423224597746055613170189553155448723574034027703057539842884353245550035136332261366798347066694280581679469794679256476247504446170947831702584462835007293991652923 : Int) * 1099511627776 ≤ (1467707204594 : Int) * ((6198883056640625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 91102336296215256028206376189909898443411722073750988080293734080247197407987241230128198327259056995706907979609219030096258692248276327275578466404710075441610752 rfl
  have hBridge18 : (rup q11EdgeS005G028082F02AtanPositive.hi) = N3.frac (1467707204594) 1099511627776 := root129_rup_cert (1467707204594 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G028082F02AtanValue.lo = N3.frac (91731700287) (68719476736) := by simp only [q11EdgeS005G028082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G028082F02AtanValue.hi = N3.frac (733853602297) (549755813888) := by simp only [q11EdgeS005G028082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1467707204592 : Int) * 68719476736 = (91731700287 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G028082F02AtanPositive.lo) = q11EdgeS005G028082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1467707204594 : Int) * 549755813888 = (733853602297 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G028082F02AtanPositive.hi) = q11EdgeS005G028082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G028082F02 : EV := ⟨⟨((796673543417 : Rat) / 1099511627776), ((398336771711 : Rat) / 549755813888)⟩, ⟨((2118647881229 : Rat) / 2199023255552), ((2118647881231 : Rat) / 2199023255552)⟩, ⟨((91731700287 : Rat) / 68719476736), ((733853602297 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G028082F02AtU_exact : edge q11EdgeS005G028082F02U q11EdgeS005G028082Y = q11EdgeS005G028082F02 := by
  refine q11Edge082_exact q11EdgeS005G028082F02U q11EdgeS005G028082Y q11EdgeS005G028082F02LogArgument q11EdgeS005G028082F02AtanArgument q11EdgeS005G028082F02LogValue q11EdgeS005G028082F02AtanValue q11EdgeS005G028082F02
    q11EdgeS005G028082F02LogArgument_exact q11EdgeS005G028082F02AtanArgument_exact q11EdgeS005G028082F02LogValue_exact q11EdgeS005G028082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082F02U = N3.frac (41059978136155213837589) (16113808892737770805000) := by simp only [q11EdgeS005G028082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (16113808892737770805000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 16113808892737770805000 ≤ (41059978136155213837589 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G028082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (3222761778547554161 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 3222761778547554161 ≤ (1974174513745000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G028082F02LogValue.lo = N3.frac (2118647881229) (1099511627776) := by simp only [q11EdgeS005G028082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G028082F02LogValue.hi = N3.frac (2118647881231) (1099511627776) := by simp only [q11EdgeS005G028082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (2118647881229 : Int) * (2199023255552 : Int) = (2118647881229 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F02LogValue.lo) = N3.frac (2118647881229) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2118647881231 : Int) * (2199023255552 : Int) = (2118647881231 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F02LogValue.hi) = N3.frac (2118647881231) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G028082F02AtanValue.lo = N3.frac (91731700287) (68719476736) := by simp only [q11EdgeS005G028082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G028082F02AtanValue.hi = N3.frac (733853602297) (549755813888) := by simp only [q11EdgeS005G028082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2118647881229 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-80375374323 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F02LogValue.lo) - (1 : Rat)) = N3.frac (-80375374323) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (35434640490650981125846319759360000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (41059978136155213837589 : Int) * (-80375374323 : Int) * (35434640490650981125846319759360000 : Int) = (-3300211112387671172224325202827247 : Int) * 16113808892737770805000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F02LogValue.lo) - (1 : Rat))) = N3.frac (-3300211112387671172224325202827247) (35434640490650981125846319759360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3460414110415134875570929664 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1974174513745000000 : Int) * (91731700287 : Int) * (3460414110415134875570929664 : Int) = (2829599762642035967887734375 : Int) * 3222761778547554161 * 68719476736 := by decide +kernel
  have hBridge52 : (q11EdgeS005G028082Y * q11EdgeS005G028082F02AtanValue.lo) = N3.frac (2829599762642035967887734375) (3460414110415134875570929664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (35434640490650981125846319759360000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3460414110415134875570929664 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (35434640490650981125846319759360000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-3300211112387671172224325202827247 : Int) * 3460414110415134875570929664 + (2829599762642035967887734375 : Int) * 35434640490650981125846319759360000) * (35434640490650981125846319759360000 : Int) = (25674890457066777138946074797172753 : Int) * 35434640490650981125846319759360000 * 3460414110415134875570929664 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082F02AtanValue.lo)) = N3.frac (25674890457066777138946074797172753) (35434640490650981125846319759360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2118647881231 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-80375374321 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F02LogValue.hi) - (1 : Rat)) = N3.frac (-80375374321) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (35434640490650981125846319759360000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (41059978136155213837589 : Int) * (-80375374321 : Int) * (35434640490650981125846319759360000 : Int) = (-3300211112305551215952014775152069 : Int) * 16113808892737770805000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F02LogValue.hi) - (1 : Rat))) = N3.frac (-3300211112305551215952014775152069) (35434640490650981125846319759360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (27683312883321079004567437312 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1974174513745000000 : Int) * (733853602297 : Int) * (27683312883321079004567437312 : Int) = (22636798101167134219879140625 : Int) * 3222761778547554161 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G028082Y * q11EdgeS005G028082F02AtanValue.hi) = N3.frac (22636798101167134219879140625) (27683312883321079004567437312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (35434640490650981125846319759360000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (27683312883321079004567437312 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (35434640490650981125846319759360000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-3300211112305551215952014775152069 : Int) * 27683312883321079004567437312 + (22636798101167134219879140625 : Int) * 35434640490650981125846319759360000) * (35434640490650981125846319759360000 : Int) = (25674890457188380585493285224847931 : Int) * 35434640490650981125846319759360000 * 27683312883321079004567437312 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082F02AtanValue.hi)) = N3.frac (25674890457188380585493285224847931) (35434640490650981125846319759360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (35434640490650981125846319759360000 : Nat) := by decide +kernel
  have hInt79 : (796673543417 : Int) * 35434640490650981125846319759360000 ≤ (25674890457066777138946074797172753 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (25674890457066777138946074797172753 : Int) * 1099511627776 < ((796673543417 : Int)+1) * 35434640490650981125846319759360000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082F02AtanValue.lo))) = N3.frac (796673543417) 1099511627776 := root129_rdn_cert (796673543417 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (35434640490650981125846319759360000 : Nat) := by decide +kernel
  have hInt83 : ((796673543422 : Int)-1) * 35434640490650981125846319759360000 < (25674890457188380585493285224847931 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (25674890457188380585493285224847931 : Int) * 1099511627776 ≤ (796673543422 : Int) * 35434640490650981125846319759360000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082F02AtanValue.hi))) = N3.frac (796673543422) 1099511627776 := root129_rup_cert (796673543422 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G028082F02.g.lo = N3.frac (796673543417) (1099511627776) := by simp only [q11EdgeS005G028082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (796673543417 : Int) * 1099511627776 = (796673543417 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082F02AtanValue.lo))) = q11EdgeS005G028082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G028082F02.g.hi = N3.frac (398336771711) (549755813888) := by simp only [q11EdgeS005G028082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (796673543422 : Int) * 549755813888 = (398336771711 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082F02AtanValue.hi))) = q11EdgeS005G028082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G028082F02.l.lo = N3.frac (2118647881229) (2199023255552) := by simp only [q11EdgeS005G028082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2118647881229 : Int) * 2199023255552 = (2118647881229 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F02LogValue.lo) = q11EdgeS005G028082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G028082F02.l.hi = N3.frac (2118647881231) (2199023255552) := by simp only [q11EdgeS005G028082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2118647881231 : Int) * 2199023255552 = (2118647881231 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F02LogValue.hi) = q11EdgeS005G028082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G028082F02.a.lo = N3.frac (91731700287) (68719476736) := by simp only [q11EdgeS005G028082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (91731700287 : Int) * 68719476736 = (91731700287 : Int) * 68719476736 := by decide +kernel
  have hBridge110 : q11EdgeS005G028082F02AtanValue.lo = q11EdgeS005G028082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G028082F02.a.hi = N3.frac (733853602297) (549755813888) := by simp only [q11EdgeS005G028082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (733853602297 : Int) * 549755813888 = (733853602297 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G028082F02AtanValue.hi = q11EdgeS005G028082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G028082F02_exact : edge (q11EdgeS005G028082X + frequencyEdge 2) q11EdgeS005G028082Y = q11EdgeS005G028082F02 := by
  rw [q11EdgeS005G028082F02U_exact]
  exact q11EdgeS005G028082F02AtU_exact

end Li2Lean.P0.Q11Data
end
