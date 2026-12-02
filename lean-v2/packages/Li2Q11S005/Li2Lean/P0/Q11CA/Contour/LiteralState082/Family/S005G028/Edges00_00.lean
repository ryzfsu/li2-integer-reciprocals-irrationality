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

def q11EdgeS005G028082P00U : Rat := ((-3252996318873655876161 : Rat) / 16113808892737770805000)
def q11EdgeS005G028082P00LogArgument : Rat := ((108016110318613235669590493540346644568097921 : Rat) / 259654837031674863180278301880710348025000000)
def q11EdgeS005G028082P00AtanArgument : Rat := ((-3252996318873655876161 : Rat) / 9870872568725000000000)
theorem q11EdgeS005G028082P00U_exact : q11EdgeS005G028082X - pinnedEdge 0 = q11EdgeS005G028082P00U := by
  have hBridge1 : q11EdgeS005G028082X = N3.frac (775455904310786825089) (16113808892737770805000) := by simp only [q11EdgeS005G028082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((775455904310786825089 : Int) * 32 - (8 : Int) * 16113808892737770805000) * (16113808892737770805000 : Int) = (-3252996318873655876161 : Int) * 16113808892737770805000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G028082X - pinnedEdge 0) = N3.frac (-3252996318873655876161) (16113808892737770805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G028082P00U = N3.frac (-3252996318873655876161) (16113808892737770805000) := by simp only [q11EdgeS005G028082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-3252996318873655876161 : Int) * 16113808892737770805000 = (-3252996318873655876161 : Int) * 16113808892737770805000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G028082X - pinnedEdge 0) = q11EdgeS005G028082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G028082P00LogArgument_exact : q11EdgeS005G028082P00U ^ 2 + q11EdgeS005G028082Y ^ 2 = q11EdgeS005G028082P00LogArgument := by
  have hBridge1 : q11EdgeS005G028082P00U = N3.frac (-3252996318873655876161) (16113808892737770805000) := by simp only [q11EdgeS005G028082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3252996318873655876161 : Int) * (-3252996318873655876161 : Int) * (259654837031674863180278301880710348025000000 : Int) = (10581985050605555821464868540346644568097921 : Int) * 16113808892737770805000 * 16113808892737770805000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P00U * q11EdgeS005G028082P00U) = N3.frac (10581985050605555821464868540346644568097921) (259654837031674863180278301880710348025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P00U ^ 2) = (q11EdgeS005G028082P00U * q11EdgeS005G028082P00U) := pow_two q11EdgeS005G028082P00U
  have hBridge8 : (q11EdgeS005G028082P00U ^ 2) = N3.frac (10581985050605555821464868540346644568097921) (259654837031674863180278301880710348025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((10581985050605555821464868540346644568097921 : Int) * 10386193481266994527211132075228413921 + (3897365010720307193925025000000000000 : Int) * 259654837031674863180278301880710348025000000) * (259654837031674863180278301880710348025000000 : Int) = (108016110318613235669590493540346644568097921 : Int) * 259654837031674863180278301880710348025000000 * 10386193481266994527211132075228413921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G028082P00U ^ 2) + (q11EdgeS005G028082Y ^ 2)) = N3.frac (108016110318613235669590493540346644568097921) (259654837031674863180278301880710348025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G028082P00LogArgument = N3.frac (108016110318613235669590493540346644568097921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (108016110318613235669590493540346644568097921 : Int) * 259654837031674863180278301880710348025000000 = (108016110318613235669590493540346644568097921 : Int) * 259654837031674863180278301880710348025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G028082P00U ^ 2) + (q11EdgeS005G028082Y ^ 2)) = q11EdgeS005G028082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G028082P00AtanArgument_exact : q11EdgeS005G028082P00U / q11EdgeS005G028082Y = q11EdgeS005G028082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G028082P00U = N3.frac (-3252996318873655876161) (16113808892737770805000) := by simp only [q11EdgeS005G028082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082Y = N3.frac (1974174513745000000) (3222761778547554161) := by simp only [q11EdgeS005G028082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1974174513745000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3252996318873655876161 : Int) * 3222761778547554161 * (9870872568725000000000 : Int) = (-3252996318873655876161 : Int) * 16113808892737770805000 * (1974174513745000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P00U / q11EdgeS005G028082Y) = N3.frac (-3252996318873655876161) (9870872568725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G028082P00AtanArgument = N3.frac (-3252996318873655876161) (9870872568725000000000) := by simp only [q11EdgeS005G028082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-3252996318873655876161 : Int) * 9870872568725000000000 = (-3252996318873655876161 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G028082P00U / q11EdgeS005G028082Y) = q11EdgeS005G028082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G028082P00LogK : Int := -1
def q11EdgeS005G028082P00LogDown : Rat := ((114348889703 : Rat) / 137438953472)
def q11EdgeS005G028082P00LogUp : Rat := ((914791117625 : Rat) / 1099511627776)
def q11EdgeS005G028082P00LogY : Rat := ((-23090063769 : Rat) / 251787843175)
theorem q11EdgeS005G028082P00LogK_exact : logRed q11EdgeS005G028082P00LogArgument = q11EdgeS005G028082P00LogK := by
  have hBridge1 : q11EdgeS005G028082P00LogArgument = N3.frac (108016110318613235669590493540346644568097921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (259654837031674863180278301880710348025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (93211409959437026141149885794983727071900481 : Int) * 108016110318613235669590493540346644568097921 + (-38775838171286656652809158428018024380157471 : Int) * 259654837031674863180278301880710348025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G028082P00LogArgument.num = (108016110318613235669590493540346644568097921 : Int) ∧ q11EdgeS005G028082P00LogArgument.den = (259654837031674863180278301880710348025000000 : Nat) := N3.canonical hInt2 (93211409959437026141149885794983727071900481) (-38775838171286656652809158428018024380157471) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 108016110318613235669590493540346644568097921 := by decide +kernel
  have hInt6 : (108016110318613235669590493540346644568097921 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 108016110318613235669590493540346644568097921 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 147 ≤ 259654837031674863180278301880710348025000000 := by decide +kernel
  have hInt9 : (259654837031674863180278301880710348025000000 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 259654837031674863180278301880710348025000000 = 147 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (129827418515837431590139150940355174012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (108016110318613235669590493540346644568097921 : Int) * 2 * (129827418515837431590139150940355174012500000 : Int) = (108016110318613235669590493540346644568097921 : Int) * 259654837031674863180278301880710348025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G028082P00LogArgument / pow2z (-1 : Int)) = N3.frac (108016110318613235669590493540346644568097921) (129827418515837431590139150940355174012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (129827418515837431590139150940355174012500000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (108016110318613235669590493540346644568097921 : Int) * 3 ≤ (4 : Int) * 129827418515837431590139150940355174012500000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G028082P00LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (129827418515837431590139150940355174012500000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 129827418515837431590139150940355174012500000 ≤ (108016110318613235669590493540346644568097921 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G028082P00LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (146 : Int) - 147 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G028082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G028082P00LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 108016110318613235669590493540346644568097921 : Int) - (Nat.log2 259654837031674863180278301880710348025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G028082P00LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G028082P00LogDown_exact : rdn (q11EdgeS005G028082P00LogArgument / pow2z q11EdgeS005G028082P00LogK) = q11EdgeS005G028082P00LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G028082P00LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G028082P00LogK]
  have hBridge9 : pow2z q11EdgeS005G028082P00LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G028082P00LogArgument = N3.frac (108016110318613235669590493540346644568097921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (129827418515837431590139150940355174012500000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (108016110318613235669590493540346644568097921 : Int) * 2 * (129827418515837431590139150940355174012500000 : Int) = (108016110318613235669590493540346644568097921 : Int) * 259654837031674863180278301880710348025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G028082P00LogArgument / pow2z q11EdgeS005G028082P00LogK) = N3.frac (108016110318613235669590493540346644568097921) (129827418515837431590139150940355174012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (129827418515837431590139150940355174012500000 : Nat) := by decide +kernel
  have hInt18 : (914791117624 : Int) * 129827418515837431590139150940355174012500000 ≤ (108016110318613235669590493540346644568097921 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (108016110318613235669590493540346644568097921 : Int) * 1099511627776 < ((914791117624 : Int)+1) * 129827418515837431590139150940355174012500000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G028082P00LogArgument / pow2z q11EdgeS005G028082P00LogK)) = N3.frac (914791117624) 1099511627776 := root129_rdn_cert (914791117624 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G028082P00LogDown = N3.frac (114348889703) (137438953472) := by simp only [q11EdgeS005G028082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (914791117624 : Int) * 137438953472 = (114348889703 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G028082P00LogArgument / pow2z q11EdgeS005G028082P00LogK)) = q11EdgeS005G028082P00LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G028082P00LogUp_exact : rup (q11EdgeS005G028082P00LogArgument / pow2z q11EdgeS005G028082P00LogK) = q11EdgeS005G028082P00LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G028082P00LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G028082P00LogK]
  have hBridge16 : pow2z q11EdgeS005G028082P00LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G028082P00LogArgument = N3.frac (108016110318613235669590493540346644568097921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (129827418515837431590139150940355174012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (108016110318613235669590493540346644568097921 : Int) * 2 * (129827418515837431590139150940355174012500000 : Int) = (108016110318613235669590493540346644568097921 : Int) * 259654837031674863180278301880710348025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G028082P00LogArgument / pow2z q11EdgeS005G028082P00LogK) = N3.frac (108016110318613235669590493540346644568097921) (129827418515837431590139150940355174012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (129827418515837431590139150940355174012500000 : Nat) := by decide +kernel
  have hInt25 : ((914791117625 : Int)-1) * 129827418515837431590139150940355174012500000 < (108016110318613235669590493540346644568097921 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (108016110318613235669590493540346644568097921 : Int) * 1099511627776 ≤ (914791117625 : Int) * 129827418515837431590139150940355174012500000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G028082P00LogArgument / pow2z q11EdgeS005G028082P00LogK)) = N3.frac (914791117625) 1099511627776 := root129_rup_cert (914791117625 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G028082P00LogUp = N3.frac (914791117625) (1099511627776) := by simp only [q11EdgeS005G028082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (914791117625 : Int) * 1099511627776 = (914791117625 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G028082P00LogArgument / pow2z q11EdgeS005G028082P00LogK)) = q11EdgeS005G028082P00LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G028082P00LogY_exact : logCoordinate q11EdgeS005G028082P00LogDown = q11EdgeS005G028082P00LogY := by
  have hBridge1 : q11EdgeS005G028082P00LogDown = N3.frac (114348889703) (137438953472) := by simp only [q11EdgeS005G028082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((114348889703 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-23090063769 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G028082P00LogDown - (1 : Rat)) = N3.frac (-23090063769) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((114348889703 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (251787843175 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G028082P00LogDown + (1 : Rat)) = N3.frac (251787843175) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (251787843175 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (251787843175 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-23090063769 : Int) * 137438953472 * (251787843175 : Int) = (-23090063769 : Int) * 137438953472 * (251787843175 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G028082P00LogDown - (1 : Rat)) / (q11EdgeS005G028082P00LogDown + (1 : Rat))) = N3.frac (-23090063769) (251787843175) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G028082P00LogDown = ((q11EdgeS005G028082P00LogDown - (1 : Rat)) / (q11EdgeS005G028082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G028082P00LogDown = N3.frac (-23090063769) (251787843175) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G028082P00LogY = N3.frac (-23090063769) (251787843175) := by simp only [q11EdgeS005G028082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (251787843175 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (251787843175 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-23090063769 : Int) * 251787843175 = (-23090063769 : Int) * 251787843175 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G028082P00LogDown = q11EdgeS005G028082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G028082P00LogH0 : Rat := ((79078821933169262043576966939461480576002869888044603574683171138195085852813691634340434143632978435674468152352732 : Rat) / 78856646087070011898635898466971389285071661231265801162767958748058412321247453784108651275749015900897979736328125)
def q11EdgeS005G028082P00LogH1 : Rat := ((1250166429810085457206487296152477944436500433364844233392194865391112728929119217573730898861 : Rat) / 3731556667457281062811215882079531722657424455296077247924635578153923425082257066497802734375)
def q11EdgeS005G028082P00LogH2 : Rat := ((3947728875485157790115700219115425045609866803564290743601456800941792 : Rat) / 19620012112542179237283776342330284197798605312725384151438831298828125)
def q11EdgeS005G028082P00LogH3 : Rat := ((44502309815614495419656271945519013063825372247 : Rat) / 309477981658475256508202992649253432003030078125)
def q11EdgeS005G028082P00LogH4 : Rat := ((702166657081610713255124 : Rat) / 6276314679101121013981875)
def q11EdgeS005G028082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G028082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G028082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G028082P00LogP1 : Rat := ((533151044856486485361 : Rat) / 63397117970718394080625)
def q11EdgeS005G028082P00LogP2 : Rat := ((284250036631563264417784833374038467300321 : Rat) / 4019194566993185149457181722717577039000390625)
def q11EdgeS005G028082P00LogP3 : Rat := ((151548204030612512614693159701043093214987224645991259357100881 : Rat) / 254805352110937392691997095354938755815566302762667326642062744140625)
def q11EdgeS005G028082P00LogP4 : Rat := ((80798083325045057692937872815697673796354035659981084348673914683159301986006703041 : Rat) / 16153924967347537068446822000344293171677162144138862545128292546120880628061718902587890625)
def q11EdgeS005G028082P00LogP5 : Rat := ((43077582547149230267003120329216268211342123044714878199213218602430718120191029570976033094973320682801 : Rat) / 1024112286845065089592674006064563497208722873133322093022960503221537822353863036157255211373363842868804931640625)
def q11EdgeS005G028082P00LogP6 : Rat := ((22966858144904158614305310656141263239851676346462920917543217751675488699698035029466455830728859354061864541919397210976161 : Rat) / 64925767464378786802000200027083839767419257469039759491558962379455628806312282003072452116111795752584227245649840850889682769775390625)
theorem q11EdgeS005G028082P00LogH6_exact : hsum (q11EdgeS005G028082P00LogY ^ 2) 6 0 = q11EdgeS005G028082P00LogH6 := by
  have hBridge1 : q11EdgeS005G028082P00LogY = N3.frac (-23090063769) (251787843175) := by simp only [q11EdgeS005G028082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (251787843175 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (251787843175 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (63397117970718394080625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-23090063769 : Int) * (-23090063769 : Int) * (63397117970718394080625 : Int) = (533151044856486485361 : Int) * 251787843175 * 251787843175 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogY) = N3.frac (533151044856486485361) (63397117970718394080625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P00LogY ^ 2) = (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogY) := pow_two q11EdgeS005G028082P00LogY
  have hBridge8 : (q11EdgeS005G028082P00LogY ^ 2) = N3.frac (533151044856486485361) (63397117970718394080625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G028082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G028082P00LogH5_exact : hsum (q11EdgeS005G028082P00LogY ^ 2) 5 1 = q11EdgeS005G028082P00LogH5 := by
  have hBridge1 : q11EdgeS005G028082P00LogY = N3.frac (-23090063769) (251787843175) := by simp only [q11EdgeS005G028082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (251787843175 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (251787843175 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (63397117970718394080625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-23090063769 : Int) * (-23090063769 : Int) * (63397117970718394080625 : Int) = (533151044856486485361 : Int) * 251787843175 * 251787843175 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogY) = N3.frac (533151044856486485361) (63397117970718394080625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P00LogY ^ 2) = (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogY) := pow_two q11EdgeS005G028082P00LogY
  have hBridge8 : (q11EdgeS005G028082P00LogY ^ 2) = N3.frac (533151044856486485361) (63397117970718394080625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (63397117970718394080625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (533151044856486485361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 63397117970718394080625 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P00LogY ^ 2) * q11EdgeS005G028082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G028082P00LogY ^ 2) * q11EdgeS005G028082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G028082P00LogY ^ 2) * q11EdgeS005G028082P00LogH6)) = q11EdgeS005G028082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P00LogY ^ 2) 5 0 q11EdgeS005G028082P00LogH6 q11EdgeS005G028082P00LogH5 q11EdgeS005G028082P00LogH6_exact hBridge32
theorem q11EdgeS005G028082P00LogH4_exact : hsum (q11EdgeS005G028082P00LogY ^ 2) 4 2 = q11EdgeS005G028082P00LogH4 := by
  have hBridge1 : q11EdgeS005G028082P00LogY = N3.frac (-23090063769) (251787843175) := by simp only [q11EdgeS005G028082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (251787843175 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (251787843175 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (63397117970718394080625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-23090063769 : Int) * (-23090063769 : Int) * (63397117970718394080625 : Int) = (533151044856486485361 : Int) * 251787843175 * 251787843175 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogY) = N3.frac (533151044856486485361) (63397117970718394080625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P00LogY ^ 2) = (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogY) := pow_two q11EdgeS005G028082P00LogY
  have hBridge8 : (q11EdgeS005G028082P00LogY ^ 2) = N3.frac (533151044856486485361) (63397117970718394080625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P00LogH4 = N3.frac (702166657081610713255124) (6276314679101121013981875) := by simp only [q11EdgeS005G028082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (63397117970718394080625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (697368297677902334886875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (533151044856486485361 : Int) * (1 : Int) * (697368297677902334886875 : Int) = (533151044856486485361 : Int) * 63397117970718394080625 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P00LogY ^ 2) * q11EdgeS005G028082P00LogH5) = N3.frac (533151044856486485361) (697368297677902334886875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (697368297677902334886875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6276314679101121013981875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 697368297677902334886875 + (533151044856486485361 : Int) * 9) * (6276314679101121013981875 : Int) = (702166657081610713255124 : Int) * 9 * 697368297677902334886875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G028082P00LogY ^ 2) * q11EdgeS005G028082P00LogH5)) = N3.frac (702166657081610713255124) (6276314679101121013981875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6276314679101121013981875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6276314679101121013981875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (702166657081610713255124 : Int) * 6276314679101121013981875 = (702166657081610713255124 : Int) * 6276314679101121013981875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G028082P00LogY ^ 2) * q11EdgeS005G028082P00LogH5)) = q11EdgeS005G028082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P00LogY ^ 2) 4 1 q11EdgeS005G028082P00LogH5 q11EdgeS005G028082P00LogH4 q11EdgeS005G028082P00LogH5_exact hBridge32
theorem q11EdgeS005G028082P00LogH3_exact : hsum (q11EdgeS005G028082P00LogY ^ 2) 3 3 = q11EdgeS005G028082P00LogH3 := by
  have hBridge1 : q11EdgeS005G028082P00LogY = N3.frac (-23090063769) (251787843175) := by simp only [q11EdgeS005G028082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (251787843175 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (251787843175 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (63397117970718394080625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-23090063769 : Int) * (-23090063769 : Int) * (63397117970718394080625 : Int) = (533151044856486485361 : Int) * 251787843175 * 251787843175 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogY) = N3.frac (533151044856486485361) (63397117970718394080625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P00LogY ^ 2) = (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogY) := pow_two q11EdgeS005G028082P00LogY
  have hBridge8 : (q11EdgeS005G028082P00LogY ^ 2) = N3.frac (533151044856486485361) (63397117970718394080625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P00LogH3 = N3.frac (44502309815614495419656271945519013063825372247) (309477981658475256508202992649253432003030078125) := by simp only [q11EdgeS005G028082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P00LogH4 = N3.frac (702166657081610713255124) (6276314679101121013981875) := by simp only [q11EdgeS005G028082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (63397117970718394080625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6276314679101121013981875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (44211140236925036644028998949893347429004296875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (533151044856486485361 : Int) * (702166657081610713255124 : Int) * (44211140236925036644028998949893347429004296875 : Int) = (41595654098494110803896142232237947831582196 : Int) * 63397117970718394080625 * 6276314679101121013981875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P00LogY ^ 2) * q11EdgeS005G028082P00LogH4) = N3.frac (41595654098494110803896142232237947831582196) (44211140236925036644028998949893347429004296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (44211140236925036644028998949893347429004296875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (309477981658475256508202992649253432003030078125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 44211140236925036644028998949893347429004296875 + (41595654098494110803896142232237947831582196 : Int) * 7) * (309477981658475256508202992649253432003030078125 : Int) = (44502309815614495419656271945519013063825372247 : Int) * 7 * 44211140236925036644028998949893347429004296875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G028082P00LogY ^ 2) * q11EdgeS005G028082P00LogH4)) = N3.frac (44502309815614495419656271945519013063825372247) (309477981658475256508202992649253432003030078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (309477981658475256508202992649253432003030078125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (309477981658475256508202992649253432003030078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (44502309815614495419656271945519013063825372247 : Int) * 309477981658475256508202992649253432003030078125 = (44502309815614495419656271945519013063825372247 : Int) * 309477981658475256508202992649253432003030078125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G028082P00LogY ^ 2) * q11EdgeS005G028082P00LogH4)) = q11EdgeS005G028082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P00LogY ^ 2) 3 2 q11EdgeS005G028082P00LogH4 q11EdgeS005G028082P00LogH3 q11EdgeS005G028082P00LogH4_exact hBridge32
theorem q11EdgeS005G028082P00LogH2_exact : hsum (q11EdgeS005G028082P00LogY ^ 2) 2 4 = q11EdgeS005G028082P00LogH2 := by
  have hBridge1 : q11EdgeS005G028082P00LogY = N3.frac (-23090063769) (251787843175) := by simp only [q11EdgeS005G028082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (251787843175 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (251787843175 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (63397117970718394080625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-23090063769 : Int) * (-23090063769 : Int) * (63397117970718394080625 : Int) = (533151044856486485361 : Int) * 251787843175 * 251787843175 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogY) = N3.frac (533151044856486485361) (63397117970718394080625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P00LogY ^ 2) = (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogY) := pow_two q11EdgeS005G028082P00LogY
  have hBridge8 : (q11EdgeS005G028082P00LogY ^ 2) = N3.frac (533151044856486485361) (63397117970718394080625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P00LogH2 = N3.frac (3947728875485157790115700219115425045609866803564290743601456800941792) (19620012112542179237283776342330284197798605312725384151438831298828125) := by simp only [q11EdgeS005G028082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P00LogH3 = N3.frac (44502309815614495419656271945519013063825372247) (309477981658475256508202992649253432003030078125) := by simp only [q11EdgeS005G028082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (63397117970718394080625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (309477981658475256508202992649253432003030078125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (19620012112542179237283776342330284197798605312725384151438831298828125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (533151044856486485361 : Int) * (44502309815614495419656271945519013063825372247 : Int) * (19620012112542179237283776342330284197798605312725384151438831298828125 : Int) = (23726452976721942658944950649368206050145741019213913313690541176167 : Int) * 63397117970718394080625 * 309477981658475256508202992649253432003030078125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P00LogY ^ 2) * q11EdgeS005G028082P00LogH3) = N3.frac (23726452976721942658944950649368206050145741019213913313690541176167) (19620012112542179237283776342330284197798605312725384151438831298828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (19620012112542179237283776342330284197798605312725384151438831298828125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (19620012112542179237283776342330284197798605312725384151438831298828125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 19620012112542179237283776342330284197798605312725384151438831298828125 + (23726452976721942658944950649368206050145741019213913313690541176167 : Int) * 5) * (19620012112542179237283776342330284197798605312725384151438831298828125 : Int) = (3947728875485157790115700219115425045609866803564290743601456800941792 : Int) * 5 * 19620012112542179237283776342330284197798605312725384151438831298828125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G028082P00LogY ^ 2) * q11EdgeS005G028082P00LogH3)) = N3.frac (3947728875485157790115700219115425045609866803564290743601456800941792) (19620012112542179237283776342330284197798605312725384151438831298828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19620012112542179237283776342330284197798605312725384151438831298828125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (19620012112542179237283776342330284197798605312725384151438831298828125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3947728875485157790115700219115425045609866803564290743601456800941792 : Int) * 19620012112542179237283776342330284197798605312725384151438831298828125 = (3947728875485157790115700219115425045609866803564290743601456800941792 : Int) * 19620012112542179237283776342330284197798605312725384151438831298828125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G028082P00LogY ^ 2) * q11EdgeS005G028082P00LogH3)) = q11EdgeS005G028082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P00LogY ^ 2) 2 3 q11EdgeS005G028082P00LogH3 q11EdgeS005G028082P00LogH2 q11EdgeS005G028082P00LogH3_exact hBridge32
theorem q11EdgeS005G028082P00LogH1_exact : hsum (q11EdgeS005G028082P00LogY ^ 2) 1 5 = q11EdgeS005G028082P00LogH1 := by
  have hBridge1 : q11EdgeS005G028082P00LogY = N3.frac (-23090063769) (251787843175) := by simp only [q11EdgeS005G028082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (251787843175 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (251787843175 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (63397117970718394080625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-23090063769 : Int) * (-23090063769 : Int) * (63397117970718394080625 : Int) = (533151044856486485361 : Int) * 251787843175 * 251787843175 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogY) = N3.frac (533151044856486485361) (63397117970718394080625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P00LogY ^ 2) = (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogY) := pow_two q11EdgeS005G028082P00LogY
  have hBridge8 : (q11EdgeS005G028082P00LogY ^ 2) = N3.frac (533151044856486485361) (63397117970718394080625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P00LogH1 = N3.frac (1250166429810085457206487296152477944436500433364844233392194865391112728929119217573730898861) (3731556667457281062811215882079531722657424455296077247924635578153923425082257066497802734375) := by simp only [q11EdgeS005G028082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P00LogH2 = N3.frac (3947728875485157790115700219115425045609866803564290743601456800941792) (19620012112542179237283776342330284197798605312725384151438831298828125) := by simp only [q11EdgeS005G028082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (63397117970718394080625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (19620012112542179237283776342330284197798605312725384151438831298828125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1243852222485760354270405294026510574219141485098692415974878526051307808360752355499267578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (533151044856486485361 : Int) * (3947728875485157790115700219115425045609866803564290743601456800941792 : Int) * (1243852222485760354270405294026510574219141485098692415974878526051307808360752355499267578125 : Int) = (2104735774775034312027334041989123405786316088717272472438779779934973522788954024821106912 : Int) * 63397117970718394080625 * 19620012112542179237283776342330284197798605312725384151438831298828125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P00LogY ^ 2) * q11EdgeS005G028082P00LogH2) = N3.frac (2104735774775034312027334041989123405786316088717272472438779779934973522788954024821106912) (1243852222485760354270405294026510574219141485098692415974878526051307808360752355499267578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1243852222485760354270405294026510574219141485098692415974878526051307808360752355499267578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3731556667457281062811215882079531722657424455296077247924635578153923425082257066497802734375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1243852222485760354270405294026510574219141485098692415974878526051307808360752355499267578125 + (2104735774775034312027334041989123405786316088717272472438779779934973522788954024821106912 : Int) * 3) * (3731556667457281062811215882079531722657424455296077247924635578153923425082257066497802734375 : Int) = (1250166429810085457206487296152477944436500433364844233392194865391112728929119217573730898861 : Int) * 3 * 1243852222485760354270405294026510574219141485098692415974878526051307808360752355499267578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G028082P00LogY ^ 2) * q11EdgeS005G028082P00LogH2)) = N3.frac (1250166429810085457206487296152477944436500433364844233392194865391112728929119217573730898861) (3731556667457281062811215882079531722657424455296077247924635578153923425082257066497802734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3731556667457281062811215882079531722657424455296077247924635578153923425082257066497802734375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3731556667457281062811215882079531722657424455296077247924635578153923425082257066497802734375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1250166429810085457206487296152477944436500433364844233392194865391112728929119217573730898861 : Int) * 3731556667457281062811215882079531722657424455296077247924635578153923425082257066497802734375 = (1250166429810085457206487296152477944436500433364844233392194865391112728929119217573730898861 : Int) * 3731556667457281062811215882079531722657424455296077247924635578153923425082257066497802734375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G028082P00LogY ^ 2) * q11EdgeS005G028082P00LogH2)) = q11EdgeS005G028082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P00LogY ^ 2) 1 4 q11EdgeS005G028082P00LogH2 q11EdgeS005G028082P00LogH1 q11EdgeS005G028082P00LogH2_exact hBridge32
theorem q11EdgeS005G028082P00LogH0_exact : hsum (q11EdgeS005G028082P00LogY ^ 2) 0 6 = q11EdgeS005G028082P00LogH0 := by
  have hBridge1 : q11EdgeS005G028082P00LogY = N3.frac (-23090063769) (251787843175) := by simp only [q11EdgeS005G028082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (251787843175 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (251787843175 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (63397117970718394080625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-23090063769 : Int) * (-23090063769 : Int) * (63397117970718394080625 : Int) = (533151044856486485361 : Int) * 251787843175 * 251787843175 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogY) = N3.frac (533151044856486485361) (63397117970718394080625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P00LogY ^ 2) = (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogY) := pow_two q11EdgeS005G028082P00LogY
  have hBridge8 : (q11EdgeS005G028082P00LogY ^ 2) = N3.frac (533151044856486485361) (63397117970718394080625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P00LogH0 = N3.frac (79078821933169262043576966939461480576002869888044603574683171138195085852813691634340434143632978435674468152352732) (78856646087070011898635898466971389285071661231265801162767958748058412321247453784108651275749015900897979736328125) := by simp only [q11EdgeS005G028082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P00LogH1 = N3.frac (1250166429810085457206487296152477944436500433364844233392194865391112728929119217573730898861) (3731556667457281062811215882079531722657424455296077247924635578153923425082257066497802734375) := by simp only [q11EdgeS005G028082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (63397117970718394080625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3731556667457281062811215882079531722657424455296077247924635578153923425082257066497802734375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (78856646087070011898635898466971389285071661231265801162767958748058412321247453784108651275749015900897979736328125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (533151044856486485361 : Int) * (1250166429810085457206487296152477944436500433364844233392194865391112728929119217573730898861 : Int) * (78856646087070011898635898466971389285071661231265801162767958748058412321247453784108651275749015900897979736328125 : Int) = (222175846099250144941068472490091290931208656778802411915212390136673531566237850231782867883962534776488416024607 : Int) * 63397117970718394080625 * 3731556667457281062811215882079531722657424455296077247924635578153923425082257066497802734375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P00LogY ^ 2) * q11EdgeS005G028082P00LogH1) = N3.frac (222175846099250144941068472490091290931208656778802411915212390136673531566237850231782867883962534776488416024607) (78856646087070011898635898466971389285071661231265801162767958748058412321247453784108651275749015900897979736328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (78856646087070011898635898466971389285071661231265801162767958748058412321247453784108651275749015900897979736328125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (78856646087070011898635898466971389285071661231265801162767958748058412321247453784108651275749015900897979736328125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 78856646087070011898635898466971389285071661231265801162767958748058412321247453784108651275749015900897979736328125 + (222175846099250144941068472490091290931208656778802411915212390136673531566237850231782867883962534776488416024607 : Int) * 1) * (78856646087070011898635898466971389285071661231265801162767958748058412321247453784108651275749015900897979736328125 : Int) = (79078821933169262043576966939461480576002869888044603574683171138195085852813691634340434143632978435674468152352732 : Int) * 1 * 78856646087070011898635898466971389285071661231265801162767958748058412321247453784108651275749015900897979736328125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G028082P00LogY ^ 2) * q11EdgeS005G028082P00LogH1)) = N3.frac (79078821933169262043576966939461480576002869888044603574683171138195085852813691634340434143632978435674468152352732) (78856646087070011898635898466971389285071661231265801162767958748058412321247453784108651275749015900897979736328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (78856646087070011898635898466971389285071661231265801162767958748058412321247453784108651275749015900897979736328125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (78856646087070011898635898466971389285071661231265801162767958748058412321247453784108651275749015900897979736328125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (79078821933169262043576966939461480576002869888044603574683171138195085852813691634340434143632978435674468152352732 : Int) * 78856646087070011898635898466971389285071661231265801162767958748058412321247453784108651275749015900897979736328125 = (79078821933169262043576966939461480576002869888044603574683171138195085852813691634340434143632978435674468152352732 : Int) * 78856646087070011898635898466971389285071661231265801162767958748058412321247453784108651275749015900897979736328125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G028082P00LogY ^ 2) * q11EdgeS005G028082P00LogH1)) = q11EdgeS005G028082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P00LogY ^ 2) 0 5 q11EdgeS005G028082P00LogH1 q11EdgeS005G028082P00LogH0 q11EdgeS005G028082P00LogH1_exact hBridge32
theorem q11EdgeS005G028082P00LogP0_exact : (q11EdgeS005G028082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G028082P00LogP0 := by
  have hBridge1 : q11EdgeS005G028082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G028082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G028082P00LogP1_exact : (q11EdgeS005G028082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G028082P00LogP1 := by
  have hBridge1 : q11EdgeS005G028082P00LogP1 = N3.frac (533151044856486485361) (63397117970718394080625) := by simp only [q11EdgeS005G028082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P00LogY = N3.frac (-23090063769) (251787843175) := by simp only [q11EdgeS005G028082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (251787843175 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (251787843175 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (63397117970718394080625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-23090063769 : Int) * (-23090063769 : Int) * (63397117970718394080625 : Int) = (533151044856486485361 : Int) * 251787843175 * 251787843175 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogY) = N3.frac (533151044856486485361) (63397117970718394080625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P00LogY ^ 2) = (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogY) := pow_two q11EdgeS005G028082P00LogY
  have hBridge10 : (q11EdgeS005G028082P00LogY ^ 2) = N3.frac (533151044856486485361) (63397117970718394080625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (63397117970718394080625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (63397117970718394080625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (533151044856486485361 : Int) * (63397117970718394080625 : Int) = (533151044856486485361 : Int) * 1 * 63397117970718394080625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P00LogP0 * (q11EdgeS005G028082P00LogY ^ 2)) = N3.frac (533151044856486485361) (63397117970718394080625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63397117970718394080625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (63397117970718394080625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (533151044856486485361 : Int) * 63397117970718394080625 = (533151044856486485361 : Int) * 63397117970718394080625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P00LogP0 * (q11EdgeS005G028082P00LogY ^ 2)) = q11EdgeS005G028082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P00LogY ^ 2) 0 q11EdgeS005G028082P00LogP0 q11EdgeS005G028082P00LogP1 q11EdgeS005G028082P00LogP0_exact hBridge19
theorem q11EdgeS005G028082P00LogP2_exact : (q11EdgeS005G028082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G028082P00LogP2 := by
  have hBridge1 : q11EdgeS005G028082P00LogP2 = N3.frac (284250036631563264417784833374038467300321) (4019194566993185149457181722717577039000390625) := by simp only [q11EdgeS005G028082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P00LogP1 = N3.frac (533151044856486485361) (63397117970718394080625) := by simp only [q11EdgeS005G028082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P00LogY = N3.frac (-23090063769) (251787843175) := by simp only [q11EdgeS005G028082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (251787843175 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (251787843175 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (63397117970718394080625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-23090063769 : Int) * (-23090063769 : Int) * (63397117970718394080625 : Int) = (533151044856486485361 : Int) * 251787843175 * 251787843175 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogY) = N3.frac (533151044856486485361) (63397117970718394080625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P00LogY ^ 2) = (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogY) := pow_two q11EdgeS005G028082P00LogY
  have hBridge10 : (q11EdgeS005G028082P00LogY ^ 2) = N3.frac (533151044856486485361) (63397117970718394080625) := hBridge9.trans hBridge8
  have hInt11 : (63397117970718394080625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (63397117970718394080625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4019194566993185149457181722717577039000390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (533151044856486485361 : Int) * (533151044856486485361 : Int) * (4019194566993185149457181722717577039000390625 : Int) = (284250036631563264417784833374038467300321 : Int) * 63397117970718394080625 * 63397117970718394080625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P00LogP1 * (q11EdgeS005G028082P00LogY ^ 2)) = N3.frac (284250036631563264417784833374038467300321) (4019194566993185149457181722717577039000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4019194566993185149457181722717577039000390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4019194566993185149457181722717577039000390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (284250036631563264417784833374038467300321 : Int) * 4019194566993185149457181722717577039000390625 = (284250036631563264417784833374038467300321 : Int) * 4019194566993185149457181722717577039000390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P00LogP1 * (q11EdgeS005G028082P00LogY ^ 2)) = q11EdgeS005G028082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P00LogY ^ 2) 1 q11EdgeS005G028082P00LogP1 q11EdgeS005G028082P00LogP2 q11EdgeS005G028082P00LogP1_exact hBridge19
theorem q11EdgeS005G028082P00LogP3_exact : (q11EdgeS005G028082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G028082P00LogP3 := by
  have hBridge1 : q11EdgeS005G028082P00LogP3 = N3.frac (151548204030612512614693159701043093214987224645991259357100881) (254805352110937392691997095354938755815566302762667326642062744140625) := by simp only [q11EdgeS005G028082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P00LogP2 = N3.frac (284250036631563264417784833374038467300321) (4019194566993185149457181722717577039000390625) := by simp only [q11EdgeS005G028082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P00LogY = N3.frac (-23090063769) (251787843175) := by simp only [q11EdgeS005G028082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (251787843175 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (251787843175 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (63397117970718394080625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-23090063769 : Int) * (-23090063769 : Int) * (63397117970718394080625 : Int) = (533151044856486485361 : Int) * 251787843175 * 251787843175 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogY) = N3.frac (533151044856486485361) (63397117970718394080625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P00LogY ^ 2) = (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogY) := pow_two q11EdgeS005G028082P00LogY
  have hBridge10 : (q11EdgeS005G028082P00LogY ^ 2) = N3.frac (533151044856486485361) (63397117970718394080625) := hBridge9.trans hBridge8
  have hInt11 : (4019194566993185149457181722717577039000390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (63397117970718394080625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (254805352110937392691997095354938755815566302762667326642062744140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (284250036631563264417784833374038467300321 : Int) * (533151044856486485361 : Int) * (254805352110937392691997095354938755815566302762667326642062744140625 : Int) = (151548204030612512614693159701043093214987224645991259357100881 : Int) * 4019194566993185149457181722717577039000390625 * 63397117970718394080625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P00LogP2 * (q11EdgeS005G028082P00LogY ^ 2)) = N3.frac (151548204030612512614693159701043093214987224645991259357100881) (254805352110937392691997095354938755815566302762667326642062744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (254805352110937392691997095354938755815566302762667326642062744140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (254805352110937392691997095354938755815566302762667326642062744140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (151548204030612512614693159701043093214987224645991259357100881 : Int) * 254805352110937392691997095354938755815566302762667326642062744140625 = (151548204030612512614693159701043093214987224645991259357100881 : Int) * 254805352110937392691997095354938755815566302762667326642062744140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P00LogP2 * (q11EdgeS005G028082P00LogY ^ 2)) = q11EdgeS005G028082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P00LogY ^ 2) 2 q11EdgeS005G028082P00LogP2 q11EdgeS005G028082P00LogP3 q11EdgeS005G028082P00LogP2_exact hBridge19
theorem q11EdgeS005G028082P00LogP4_exact : (q11EdgeS005G028082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G028082P00LogP4 := by
  have hBridge1 : q11EdgeS005G028082P00LogP4 = N3.frac (80798083325045057692937872815697673796354035659981084348673914683159301986006703041) (16153924967347537068446822000344293171677162144138862545128292546120880628061718902587890625) := by simp only [q11EdgeS005G028082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P00LogP3 = N3.frac (151548204030612512614693159701043093214987224645991259357100881) (254805352110937392691997095354938755815566302762667326642062744140625) := by simp only [q11EdgeS005G028082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P00LogY = N3.frac (-23090063769) (251787843175) := by simp only [q11EdgeS005G028082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (251787843175 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (251787843175 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (63397117970718394080625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-23090063769 : Int) * (-23090063769 : Int) * (63397117970718394080625 : Int) = (533151044856486485361 : Int) * 251787843175 * 251787843175 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogY) = N3.frac (533151044856486485361) (63397117970718394080625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P00LogY ^ 2) = (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogY) := pow_two q11EdgeS005G028082P00LogY
  have hBridge10 : (q11EdgeS005G028082P00LogY ^ 2) = N3.frac (533151044856486485361) (63397117970718394080625) := hBridge9.trans hBridge8
  have hInt11 : (254805352110937392691997095354938755815566302762667326642062744140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (63397117970718394080625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16153924967347537068446822000344293171677162144138862545128292546120880628061718902587890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (151548204030612512614693159701043093214987224645991259357100881 : Int) * (533151044856486485361 : Int) * (16153924967347537068446822000344293171677162144138862545128292546120880628061718902587890625 : Int) = (80798083325045057692937872815697673796354035659981084348673914683159301986006703041 : Int) * 254805352110937392691997095354938755815566302762667326642062744140625 * 63397117970718394080625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P00LogP3 * (q11EdgeS005G028082P00LogY ^ 2)) = N3.frac (80798083325045057692937872815697673796354035659981084348673914683159301986006703041) (16153924967347537068446822000344293171677162144138862545128292546120880628061718902587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16153924967347537068446822000344293171677162144138862545128292546120880628061718902587890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (16153924967347537068446822000344293171677162144138862545128292546120880628061718902587890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (80798083325045057692937872815697673796354035659981084348673914683159301986006703041 : Int) * 16153924967347537068446822000344293171677162144138862545128292546120880628061718902587890625 = (80798083325045057692937872815697673796354035659981084348673914683159301986006703041 : Int) * 16153924967347537068446822000344293171677162144138862545128292546120880628061718902587890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P00LogP3 * (q11EdgeS005G028082P00LogY ^ 2)) = q11EdgeS005G028082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P00LogY ^ 2) 3 q11EdgeS005G028082P00LogP3 q11EdgeS005G028082P00LogP4 q11EdgeS005G028082P00LogP3_exact hBridge19
theorem q11EdgeS005G028082P00LogP5_exact : (q11EdgeS005G028082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G028082P00LogP5 := by
  have hBridge1 : q11EdgeS005G028082P00LogP5 = N3.frac (43077582547149230267003120329216268211342123044714878199213218602430718120191029570976033094973320682801) (1024112286845065089592674006064563497208722873133322093022960503221537822353863036157255211373363842868804931640625) := by simp only [q11EdgeS005G028082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P00LogP4 = N3.frac (80798083325045057692937872815697673796354035659981084348673914683159301986006703041) (16153924967347537068446822000344293171677162144138862545128292546120880628061718902587890625) := by simp only [q11EdgeS005G028082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P00LogY = N3.frac (-23090063769) (251787843175) := by simp only [q11EdgeS005G028082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (251787843175 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (251787843175 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (63397117970718394080625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-23090063769 : Int) * (-23090063769 : Int) * (63397117970718394080625 : Int) = (533151044856486485361 : Int) * 251787843175 * 251787843175 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogY) = N3.frac (533151044856486485361) (63397117970718394080625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P00LogY ^ 2) = (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogY) := pow_two q11EdgeS005G028082P00LogY
  have hBridge10 : (q11EdgeS005G028082P00LogY ^ 2) = N3.frac (533151044856486485361) (63397117970718394080625) := hBridge9.trans hBridge8
  have hInt11 : (16153924967347537068446822000344293171677162144138862545128292546120880628061718902587890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (63397117970718394080625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1024112286845065089592674006064563497208722873133322093022960503221537822353863036157255211373363842868804931640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (80798083325045057692937872815697673796354035659981084348673914683159301986006703041 : Int) * (533151044856486485361 : Int) * (1024112286845065089592674006064563497208722873133322093022960503221537822353863036157255211373363842868804931640625 : Int) = (43077582547149230267003120329216268211342123044714878199213218602430718120191029570976033094973320682801 : Int) * 16153924967347537068446822000344293171677162144138862545128292546120880628061718902587890625 * 63397117970718394080625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P00LogP4 * (q11EdgeS005G028082P00LogY ^ 2)) = N3.frac (43077582547149230267003120329216268211342123044714878199213218602430718120191029570976033094973320682801) (1024112286845065089592674006064563497208722873133322093022960503221537822353863036157255211373363842868804931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1024112286845065089592674006064563497208722873133322093022960503221537822353863036157255211373363842868804931640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1024112286845065089592674006064563497208722873133322093022960503221537822353863036157255211373363842868804931640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (43077582547149230267003120329216268211342123044714878199213218602430718120191029570976033094973320682801 : Int) * 1024112286845065089592674006064563497208722873133322093022960503221537822353863036157255211373363842868804931640625 = (43077582547149230267003120329216268211342123044714878199213218602430718120191029570976033094973320682801 : Int) * 1024112286845065089592674006064563497208722873133322093022960503221537822353863036157255211373363842868804931640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P00LogP4 * (q11EdgeS005G028082P00LogY ^ 2)) = q11EdgeS005G028082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P00LogY ^ 2) 4 q11EdgeS005G028082P00LogP4 q11EdgeS005G028082P00LogP5 q11EdgeS005G028082P00LogP4_exact hBridge19
theorem q11EdgeS005G028082P00LogP6_exact : (q11EdgeS005G028082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G028082P00LogP6 := by
  have hBridge1 : q11EdgeS005G028082P00LogP6 = N3.frac (22966858144904158614305310656141263239851676346462920917543217751675488699698035029466455830728859354061864541919397210976161) (64925767464378786802000200027083839767419257469039759491558962379455628806312282003072452116111795752584227245649840850889682769775390625) := by simp only [q11EdgeS005G028082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P00LogP5 = N3.frac (43077582547149230267003120329216268211342123044714878199213218602430718120191029570976033094973320682801) (1024112286845065089592674006064563497208722873133322093022960503221537822353863036157255211373363842868804931640625) := by simp only [q11EdgeS005G028082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P00LogY = N3.frac (-23090063769) (251787843175) := by simp only [q11EdgeS005G028082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (251787843175 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (251787843175 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (63397117970718394080625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-23090063769 : Int) * (-23090063769 : Int) * (63397117970718394080625 : Int) = (533151044856486485361 : Int) * 251787843175 * 251787843175 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogY) = N3.frac (533151044856486485361) (63397117970718394080625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P00LogY ^ 2) = (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogY) := pow_two q11EdgeS005G028082P00LogY
  have hBridge10 : (q11EdgeS005G028082P00LogY ^ 2) = N3.frac (533151044856486485361) (63397117970718394080625) := hBridge9.trans hBridge8
  have hInt11 : (1024112286845065089592674006064563497208722873133322093022960503221537822353863036157255211373363842868804931640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (63397117970718394080625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (64925767464378786802000200027083839767419257469039759491558962379455628806312282003072452116111795752584227245649840850889682769775390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (43077582547149230267003120329216268211342123044714878199213218602430718120191029570976033094973320682801 : Int) * (533151044856486485361 : Int) * (64925767464378786802000200027083839767419257469039759491558962379455628806312282003072452116111795752584227245649840850889682769775390625 : Int) = (22966858144904158614305310656141263239851676346462920917543217751675488699698035029466455830728859354061864541919397210976161 : Int) * 1024112286845065089592674006064563497208722873133322093022960503221537822353863036157255211373363842868804931640625 * 63397117970718394080625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P00LogP5 * (q11EdgeS005G028082P00LogY ^ 2)) = N3.frac (22966858144904158614305310656141263239851676346462920917543217751675488699698035029466455830728859354061864541919397210976161) (64925767464378786802000200027083839767419257469039759491558962379455628806312282003072452116111795752584227245649840850889682769775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64925767464378786802000200027083839767419257469039759491558962379455628806312282003072452116111795752584227245649840850889682769775390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (64925767464378786802000200027083839767419257469039759491558962379455628806312282003072452116111795752584227245649840850889682769775390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22966858144904158614305310656141263239851676346462920917543217751675488699698035029466455830728859354061864541919397210976161 : Int) * 64925767464378786802000200027083839767419257469039759491558962379455628806312282003072452116111795752584227245649840850889682769775390625 = (22966858144904158614305310656141263239851676346462920917543217751675488699698035029466455830728859354061864541919397210976161 : Int) * 64925767464378786802000200027083839767419257469039759491558962379455628806312282003072452116111795752584227245649840850889682769775390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P00LogP5 * (q11EdgeS005G028082P00LogY ^ 2)) = q11EdgeS005G028082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P00LogY ^ 2) 5 q11EdgeS005G028082P00LogP5 q11EdgeS005G028082P00LogP6 q11EdgeS005G028082P00LogP5_exact hBridge19
def q11EdgeS005G028082P00LogPositive : QI := ⟨((-482175878451 : Rat) / 549755813888), ((-964351756899 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G028082P00LogPositive_exact : logPos q11EdgeS005G028082P00LogArgument q11EdgeS005G028082P00LogK = q11EdgeS005G028082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G028082P00LogArgument q11EdgeS005G028082P00LogK q11EdgeS005G028082P00LogDown q11EdgeS005G028082P00LogUp q11EdgeS005G028082P00LogY q11EdgeS005G028082P00LogH0 q11EdgeS005G028082P00LogP6 q11EdgeS005G028082P00LogPositive
    q11EdgeS005G028082P00LogDown_exact q11EdgeS005G028082P00LogUp_exact q11EdgeS005G028082P00LogY_exact q11EdgeS005G028082P00LogH0_exact q11EdgeS005G028082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P00LogDown = N3.frac (114348889703) (137438953472) := by simp only [q11EdgeS005G028082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082P00LogUp = N3.frac (914791117625) (1099511627776) := by simp only [q11EdgeS005G028082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G028082P00LogY = N3.frac (-23090063769) (251787843175) := by simp only [q11EdgeS005G028082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G028082P00LogH0 = N3.frac (79078821933169262043576966939461480576002869888044603574683171138195085852813691634340434143632978435674468152352732) (78856646087070011898635898466971389285071661231265801162767958748058412321247453784108651275749015900897979736328125) := by simp only [q11EdgeS005G028082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G028082P00LogP6 = N3.frac (22966858144904158614305310656141263239851676346462920917543217751675488699698035029466455830728859354061864541919397210976161) (64925767464378786802000200027083839767419257469039759491558962379455628806312282003072452116111795752584227245649840850889682769775390625) := by simp only [q11EdgeS005G028082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (114348889703 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G028082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (251787843175 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-23090063769 : Int) * 1 < (0 : Int) * 251787843175 := by decide +kernel
  have hBridge16 : q11EdgeS005G028082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G028082P00LogY) = N3.frac (23090063769) (251787843175) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-23090063769) (251787843175))
  have hInt18 : (251787843175 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (78856646087070011898635898466971389285071661231265801162767958748058412321247453784108651275749015900897979736328125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (19855144838277661551179119599627015082521498806734680949911751446171000857281741613761209394579056896315881863524913787841796875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-23090063769 : Int) * (79078821933169262043576966939461480576002869888044603574683171138195085852813691634340434143632978435674468152352732 : Int) * (19855144838277661551179119599627015082521498806734680949911751446171000857281741613761209394579056896315881863524913787841796875 : Int) = (-1825935041214274116856863423491770349019061116841959787255759775552064843903897887913222454631630377411125334162984189261366908 : Int) * 251787843175 * 78856646087070011898635898466971389285071661231265801162767958748058412321247453784108651275749015900897979736328125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogH0) = N3.frac (-1825935041214274116856863423491770349019061116841959787255759775552064843903897887913222454631630377411125334162984189261366908) (19855144838277661551179119599627015082521498806734680949911751446171000857281741613761209394579056896315881863524913787841796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (19855144838277661551179119599627015082521498806734680949911751446171000857281741613761209394579056896315881863524913787841796875 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (19855144838277661551179119599627015082521498806734680949911751446171000857281741613761209394579056896315881863524913787841796875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-1825935041214274116856863423491770349019061116841959787255759775552064843903897887913222454631630377411125334162984189261366908 : Int) * (19855144838277661551179119599627015082521498806734680949911751446171000857281741613761209394579056896315881863524913787841796875 : Int) = (-3651870082428548233713726846983540698038122233683919574511519551104129687807795775826444909263260754822250668325968378522733816 : Int) * 1 * 19855144838277661551179119599627015082521498806734680949911751446171000857281741613761209394579056896315881863524913787841796875 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogH0)) = N3.frac (-3651870082428548233713726846983540698038122233683919574511519551104129687807795775826444909263260754822250668325968378522733816) (19855144838277661551179119599627015082521498806734680949911751446171000857281741613761209394579056896315881863524913787841796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (251787843175 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (64925767464378786802000200027083839767419257469039759491558962379455628806312282003072452116111795752584227245649840850889682769775390625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16347518956337523370098786140738016599935788474089530380700365755864098707754769311065981441574253719719308510706244329127520004461705684661865234375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (23090063769 : Int) * (22966858144904158614305310656141263239851676346462920917543217751675488699698035029466455830728859354061864541919397210976161 : Int) * (16347518956337523370098786140738016599935788474089530380700365755864098707754769311065981441574253719719308510706244329127520004461705684661865234375 : Int) = (530306219139414064797600298685656999680390748941377781580076888699639840670266519874376259177951232233920601443958855259480304228810809 : Int) * 251787843175 * 64925767464378786802000200027083839767419257469039759491558962379455628806312282003072452116111795752584227245649840850889682769775390625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G028082P00LogY) * q11EdgeS005G028082P00LogP6) = N3.frac (530306219139414064797600298685656999680390748941377781580076888699639840670266519874376259177951232233920601443958855259480304228810809) (16347518956337523370098786140738016599935788474089530380700365755864098707754769311065981441574253719719308510706244329127520004461705684661865234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (251787843175 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (251787843175 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (63397117970718394080625 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-23090063769 : Int) * (-23090063769 : Int) * (63397117970718394080625 : Int) = (533151044856486485361 : Int) * 251787843175 * 251787843175 := by decide +kernel
  have hBridge37 : (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogY) = N3.frac (533151044856486485361) (63397117970718394080625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G028082P00LogY ^ 2) = (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogY) := pow_two q11EdgeS005G028082P00LogY
  have hBridge39 : (q11EdgeS005G028082P00LogY ^ 2) = N3.frac (533151044856486485361) (63397117970718394080625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (63397117970718394080625 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (63397117970718394080625 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 63397117970718394080625 - (533151044856486485361 : Int) * 1) * (63397117970718394080625 : Int) = (62863966925861907595264 : Int) * 1 * 63397117970718394080625 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G028082P00LogY ^ 2)) = N3.frac (62863966925861907595264) (63397117970718394080625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (16347518956337523370098786140738016599935788474089530380700365755864098707754769311065981441574253719719308510706244329127520004461705684661865234375 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (63397117970718394080625 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (16210041148333567400790216762450363448337023605572757325191865700344460061146620414328734813076205580614295481401015602471239680000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (62863966925861907595264 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (530306219139414064797600298685656999680390748941377781580076888699639840670266519874376259177951232233920601443958855259480304228810809 : Int) * 63397117970718394080625 * (16210041148333567400790216762450363448337023605572757325191865700344460061146620414328734813076205580614295481401015602471239680000000000000000000000 : Int) = (530306219139414064797600298685656999680390748941377781580076888699639840670266519874376259177951232233920601443958855259480304228810809 : Int) * 16347518956337523370098786140738016599935788474089530380700365755864098707754769311065981441574253719719308510706244329127520004461705684661865234375 * (62863966925861907595264 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G028082P00LogY) * q11EdgeS005G028082P00LogP6) / ((1 : Rat) - (q11EdgeS005G028082P00LogY ^ 2))) = N3.frac (530306219139414064797600298685656999680390748941377781580076888699639840670266519874376259177951232233920601443958855259480304228810809) (16210041148333567400790216762450363448337023605572757325191865700344460061146620414328734813076205580614295481401015602471239680000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (16210041148333567400790216762450363448337023605572757325191865700344460061146620414328734813076205580614295481401015602471239680000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (8105020574166783700395108381225181724168511802786378662595932850172230030573310207164367406538102790307147740700507801235619840000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (530306219139414064797600298685656999680390748941377781580076888699639840670266519874376259177951232233920601443958855259480304228810809 : Int) * (8105020574166783700395108381225181724168511802786378662595932850172230030573310207164367406538102790307147740700507801235619840000000000000000000000 : Int) = (530306219139414064797600298685656999680390748941377781580076888699639840670266519874376259177951232233920601443958855259480304228810809 : Int) * 1 * 16210041148333567400790216762450363448337023605572757325191865700344460061146620414328734813076205580614295481401015602471239680000000000000000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G028082P00LogY) * q11EdgeS005G028082P00LogP6) / ((1 : Rat) - (q11EdgeS005G028082P00LogY ^ 2)))) = N3.frac (530306219139414064797600298685656999680390748941377781580076888699639840670266519874376259177951232233920601443958855259480304228810809) (8105020574166783700395108381225181724168511802786378662595932850172230030573310207164367406538102790307147740700507801235619840000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS005G028082P00LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G028082P00LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS005G028082P00LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G028082P00LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((914791117625 : Int) * 137438953472 - (114348889703 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge71 : (q11EdgeS005G028082P00LogUp - q11EdgeS005G028082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (914791117624 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (114348889703 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 137438953472 * (914791117624 : Int) = (1 : Int) * 1099511627776 * (114348889703 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G028082P00LogUp - q11EdgeS005G028082P00LogDown) / q11EdgeS005G028082P00LogDown) = N3.frac (1) (914791117624) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (19855144838277661551179119599627015082521498806734680949911751446171000857281741613761209394579056896315881863524913787841796875 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (8105020574166783700395108381225181724168511802786378662595932850172230030573310207164367406538102790307147740700507801235619840000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (124817316842168468986084669070867798552195081762910231403977365892652342470828977190331258060686782970730075206787820139028545536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-3651870082428548233713726846983540698038122233683919574511519551104129687807795775826444909263260754822250668325968378522733816 : Int) * 8105020574166783700395108381225181724168511802786378662595932850172230030573310207164367406538102790307147740700507801235619840000000000000000000000 - (530306219139414064797600298685656999680390748941377781580076888699639840670266519874376259177951232233920601443958855259480304228810809 : Int) * 19855144838277661551179119599627015082521498806734680949911751446171000857281741613761209394579056896315881863524913787841796875) * (124817316842168468986084669070867798552195081762910231403977365892652342470828977190331258060686782970730075206787820139028545536000000000000000000000 : Int) = (-22957104007941452155865689966245950186572846012059813510882180965079738964987827511944957667729589250667117651255907660396844089092963057495497111201 : Int) * 19855144838277661551179119599627015082521498806734680949911751446171000857281741613761209394579056896315881863524913787841796875 * 8105020574166783700395108381225181724168511802786378662595932850172230030573310207164367406538102790307147740700507801235619840000000000000000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082P00LogY) * q11EdgeS005G028082P00LogP6) / ((1 : Rat) - (q11EdgeS005G028082P00LogY ^ 2))))) = N3.frac (-22957104007941452155865689966245950186572846012059813510882180965079738964987827511944957667729589250667117651255907660396844089092963057495497111201) (124817316842168468986084669070867798552195081762910231403977365892652342470828977190331258060686782970730075206787820139028545536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G028082P00LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (124817316842168468986084669070867798552195081762910231403977365892652342470828977190331258060686782970730075206787820139028545536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (124817316842168468986084669070867798552195081762910231403977365892652342470828977190331258060686782970730075206787820139028545536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-22957104007941452155865689966245950186572846012059813510882180965079738964987827511944957667729589250667117651255907660396844089092963057495497111201 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 124817316842168468986084669070867798552195081762910231403977365892652342470828977190331258060686782970730075206787820139028545536000000000000000000000) * (124817316842168468986084669070867798552195081762910231403977365892652342470828977190331258060686782970730075206787820139028545536000000000000000000000 : Int) = (-109473875262147902618400303610447701665068153775971836482527111357057979569666980991238226730147402302809159134157267247134904648495022245585519769249 : Int) * 124817316842168468986084669070867798552195081762910231403977365892652342470828977190331258060686782970730075206787820139028545536000000000000000000000 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082P00LogY) * q11EdgeS005G028082P00LogP6) / ((1 : Rat) - (q11EdgeS005G028082P00LogY ^ 2))))) + ((q11EdgeS005G028082P00LogK : Rat) * L2.hi)) = N3.frac (-109473875262147902618400303610447701665068153775971836482527111357057979569666980991238226730147402302809159134157267247134904648495022245585519769249) (124817316842168468986084669070867798552195081762910231403977365892652342470828977190331258060686782970730075206787820139028545536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (19855144838277661551179119599627015082521498806734680949911751446171000857281741613761209394579056896315881863524913787841796875 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (8105020574166783700395108381225181724168511802786378662595932850172230030573310207164367406538102790307147740700507801235619840000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (624086584210842344930423345354338992760975408814551157019886829463261712354144885951656290303433914853650376033939100695142727680000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-3651870082428548233713726846983540698038122233683919574511519551104129687807795775826444909263260754822250668325968378522733816 : Int) * 8105020574166783700395108381225181724168511802786378662595932850172230030573310207164367406538102790307147740700507801235619840000000000000000000000 + (530306219139414064797600298685656999680390748941377781580076888699639840670266519874376259177951232233920601443958855259480304228810809 : Int) * 19855144838277661551179119599627015082521498806734680949911751446171000857281741613761209394579056896315881863524913787841796875) * (624086584210842344930423345354338992760975408814551157019886829463261712354144885951656290303433914853650376033939100695142727680000000000000000000000 : Int) = (-114785520039625593621580980065250920486866638882348287379073932647035362984079393024261567294587292309422183766515514529361850781754855320626248691419 : Int) * 19855144838277661551179119599627015082521498806734680949911751446171000857281741613761209394579056896315881863524913787841796875 * 8105020574166783700395108381225181724168511802786378662595932850172230030573310207164367406538102790307147740700507801235619840000000000000000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082P00LogY) * q11EdgeS005G028082P00LogP6) / ((1 : Rat) - (q11EdgeS005G028082P00LogY ^ 2))))) = N3.frac (-114785520039625593621580980065250920486866638882348287379073932647035362984079393024261567294587292309422183766515514529361850781754855320626248691419) (624086584210842344930423345354338992760975408814551157019886829463261712354144885951656290303433914853650376033939100695142727680000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (624086584210842344930423345354338992760975408814551157019886829463261712354144885951656290303433914853650376033939100695142727680000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (914791117624 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (624086584210842344930423345354338992760975408814551157019886829463261712354144885951656290303433914853650376033939100695142727680000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-114785520039625593621580980065250920486866638882348287379073932647035362984079393024261567294587292309422183766515514529361850781754855320626248691419 : Int) * 914791117624 + (1 : Int) * 624086584210842344930423345354338992760975408814551157019886829463261712354144885951656290303433914853650376033939100695142727680000000000000000000000) * (624086584210842344930423345354338992760975408814551157019886829463261712354144885951656290303433914853650376033939100695142727680000000000000000000000 : Int) = (-114785520038943376039679013942613552895518873733728058750339304813204441491700311799416662945075079046197183694065914725447938461754855320626248691419 : Int) * 624086584210842344930423345354338992760975408814551157019886829463261712354144885951656290303433914853650376033939100695142727680000000000000000000000 * 914791117624 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082P00LogY) * q11EdgeS005G028082P00LogP6) / ((1 : Rat) - (q11EdgeS005G028082P00LogY ^ 2))))) + ((q11EdgeS005G028082P00LogUp - q11EdgeS005G028082P00LogDown) / q11EdgeS005G028082P00LogDown)) = N3.frac (-114785520038943376039679013942613552895518873733728058750339304813204441491700311799416662945075079046197183694065914725447938461754855320626248691419) (624086584210842344930423345354338992760975408814551157019886829463261712354144885951656290303433914853650376033939100695142727680000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G028082P00LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (624086584210842344930423345354338992760975408814551157019886829463261712354144885951656290303433914853650376033939100695142727680000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (624086584210842344930423345354338992760975408814551157019886829463261712354144885951656290303433914853650376033939100695142727680000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-114785520038943376039679013942613552895518873733728058750339304813204441491700311799416662945075079046197183694065914725447938461754855320626248691419 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 624086584210842344930423345354338992760975408814551157019886829463261712354144885951656290303433914853650376033939100695142727680000000000000000000000) * (624086584210842344930423345354338992760975408814551157019886829463261712354144885951656290303433914853650376033939100695142727680000000000000000000000 : Int) = (-547369376309975628351727995579411467943064989207933834615802981364281093358076192366419746544809999420955734818269278744284590882731212160381219253979 : Int) * 624086584210842344930423345354338992760975408814551157019886829463261712354144885951656290303433914853650376033939100695142727680000000000000000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082P00LogY) * q11EdgeS005G028082P00LogP6) / ((1 : Rat) - (q11EdgeS005G028082P00LogY ^ 2))))) + ((q11EdgeS005G028082P00LogUp - q11EdgeS005G028082P00LogDown) / q11EdgeS005G028082P00LogDown)) + ((q11EdgeS005G028082P00LogK : Rat) * L2.lo)) = N3.frac (-547369376309975628351727995579411467943064989207933834615802981364281093358076192366419746544809999420955734818269278744284590882731212160381219253979) (624086584210842344930423345354338992760975408814551157019886829463261712354144885951656290303433914853650376033939100695142727680000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (124817316842168468986084669070867798552195081762910231403977365892652342470828977190331258060686782970730075206787820139028545536000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-964351756902 : Int) * 124817316842168468986084669070867798552195081762910231403977365892652342470828977190331258060686782970730075206787820139028545536000000000000000000000 ≤ (-109473875262147902618400303610447701665068153775971836482527111357057979569666980991238226730147402302809159134157267247134904648495022245585519769249 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-109473875262147902618400303610447701665068153775971836482527111357057979569666980991238226730147402302809159134157267247134904648495022245585519769249 : Int) * 1099511627776 < ((-964351756902 : Int)+1) * 124817316842168468986084669070867798552195081762910231403977365892652342470828977190331258060686782970730075206787820139028545536000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082P00LogY) * q11EdgeS005G028082P00LogP6) / ((1 : Rat) - (q11EdgeS005G028082P00LogY ^ 2))))) + ((q11EdgeS005G028082P00LogK : Rat) * L2.hi))) = N3.frac (-964351756902) 1099511627776 := root129_rdn_cert (-964351756902 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (624086584210842344930423345354338992760975408814551157019886829463261712354144885951656290303433914853650376033939100695142727680000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-964351756899 : Int)-1) * 624086584210842344930423345354338992760975408814551157019886829463261712354144885951656290303433914853650376033939100695142727680000000000000000000000 < (-547369376309975628351727995579411467943064989207933834615802981364281093358076192366419746544809999420955734818269278744284590882731212160381219253979 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-547369376309975628351727995579411467943064989207933834615802981364281093358076192366419746544809999420955734818269278744284590882731212160381219253979 : Int) * 1099511627776 ≤ (-964351756899 : Int) * 624086584210842344930423345354338992760975408814551157019886829463261712354144885951656290303433914853650376033939100695142727680000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082P00LogY) * q11EdgeS005G028082P00LogP6) / ((1 : Rat) - (q11EdgeS005G028082P00LogY ^ 2))))) + ((q11EdgeS005G028082P00LogUp - q11EdgeS005G028082P00LogDown) / q11EdgeS005G028082P00LogDown)) + ((q11EdgeS005G028082P00LogK : Rat) * L2.lo))) = N3.frac (-964351756899) 1099511627776 := root129_rup_cert (-964351756899 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G028082P00LogPositive.lo = N3.frac (-482175878451) (549755813888) := by simp only [q11EdgeS005G028082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G028082P00LogPositive.hi = N3.frac (-964351756899) (1099511627776) := by simp only [q11EdgeS005G028082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-964351756902 : Int) * 549755813888 = (-482175878451 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082P00LogY) * q11EdgeS005G028082P00LogP6) / ((1 : Rat) - (q11EdgeS005G028082P00LogY ^ 2))))) + ((q11EdgeS005G028082P00LogK : Rat) * L2.hi))) = q11EdgeS005G028082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-964351756899 : Int) * 1099511627776 = (-964351756899 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G028082P00LogY * q11EdgeS005G028082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082P00LogY) * q11EdgeS005G028082P00LogP6) / ((1 : Rat) - (q11EdgeS005G028082P00LogY ^ 2))))) + ((q11EdgeS005G028082P00LogUp - q11EdgeS005G028082P00LogDown) / q11EdgeS005G028082P00LogDown)) + ((q11EdgeS005G028082P00LogK : Rat) * L2.lo))) = q11EdgeS005G028082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G028082P00LogValue : QI := ⟨((-482175878451 : Rat) / 549755813888), ((-964351756899 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G028082P00LogValue_exact : logI q11EdgeS005G028082P00LogArgument = q11EdgeS005G028082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G028082P00LogArgument q11EdgeS005G028082P00LogK q11EdgeS005G028082P00LogPositive q11EdgeS005G028082P00LogValue q11EdgeS005G028082P00LogK_exact q11EdgeS005G028082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P00LogArgument = N3.frac (108016110318613235669590493540346644568097921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (259654837031674863180278301880710348025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 259654837031674863180278301880710348025000000 < (108016110318613235669590493540346644568097921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G028082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082P00LogPositive.lo = N3.frac (-482175878451) (549755813888) := by simp only [q11EdgeS005G028082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G028082P00LogPositive.hi = N3.frac (-964351756899) (1099511627776) := by simp only [q11EdgeS005G028082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G028082P00LogValue.lo = N3.frac (-482175878451) (549755813888) := by simp only [q11EdgeS005G028082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G028082P00LogValue.hi = N3.frac (-964351756899) (1099511627776) := by simp only [q11EdgeS005G028082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-482175878451 : Int) * 549755813888 = (-482175878451 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G028082P00LogPositive.lo = q11EdgeS005G028082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-964351756899 : Int) * 1099511627776 = (-964351756899 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G028082P00LogPositive.hi = q11EdgeS005G028082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G028082P00AtanMagnitude : Rat := ((3252996318873655876161 : Rat) / 9870872568725000000000)
def q11EdgeS005G028082P00AtanReduced : Rat := ((3252996318873655876161 : Rat) / 9870872568725000000000)
def q11EdgeS005G028082P00AtanRatio : Rat := ((3141112706769623504644 : Rat) / 42736486593773655876161)
def q11EdgeS005G028082P00AtanDown : Rat := ((40406807163 : Rat) / 549755813888)
def q11EdgeS005G028082P00AtanUp : Rat := ((80813614327 : Rat) / 1099511627776)
def q11EdgeS005G028082P00AtanIndex : Nat := 1
theorem q11EdgeS005G028082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G028082P00AtanArgument = q11EdgeS005G028082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G028082P00AtanArgument = N3.frac (-3252996318873655876161) (9870872568725000000000) := by simp only [q11EdgeS005G028082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-3252996318873655876161 : Int) * 1 < (0 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G028082P00AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G028082P00AtanArgument) = N3.frac (3252996318873655876161) (9870872568725000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-3252996318873655876161) (9870872568725000000000))
  have hBridge8 : q11EdgeS005G028082P00AtanMagnitude = N3.frac (3252996318873655876161) (9870872568725000000000) := by simp only [q11EdgeS005G028082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3252996318873655876161 : Int) * 9870872568725000000000 = (3252996318873655876161 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G028082P00AtanArgument) = q11EdgeS005G028082P00AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G028082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G028082P00AtanMagnitude = q11EdgeS005G028082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G028082P00AtanMagnitude = N3.frac (3252996318873655876161) (9870872568725000000000) := by simp only [q11EdgeS005G028082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (3252996318873655876161 : Int) * 1 ≤ (1 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G028082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G028082P00AtanReduced = N3.frac (3252996318873655876161) (9870872568725000000000) := by simp only [q11EdgeS005G028082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3252996318873655876161 : Int) * 9870872568725000000000 = (3252996318873655876161 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G028082P00AtanMagnitude = q11EdgeS005G028082P00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G028082P00AtanIndex_exact : atIdx q11EdgeS005G028082P00AtanReduced = q11EdgeS005G028082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G028082P00AtanReduced = N3.frac (3252996318873655876161) (9870872568725000000000) := by simp only [q11EdgeS005G028082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 9870872568725000000000 ≤ (3252996318873655876161 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G028082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (3252996318873655876161 : Int) * 8 < (3 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G028082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G028082P00AtanIndex]
theorem q11EdgeS005G028082P00AtanRatio_exact : (q11EdgeS005G028082P00AtanReduced - (q11EdgeS005G028082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G028082P00AtanReduced * ((q11EdgeS005G028082P00AtanIndex : Rat) / 4)) = q11EdgeS005G028082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G028082P00AtanReduced = N3.frac (3252996318873655876161) (9870872568725000000000) := by simp only [q11EdgeS005G028082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G028082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G028082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G028082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G028082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((3252996318873655876161 : Int) * 4 - (1 : Int) * 9870872568725000000000) * (9870872568725000000000 : Int) = (785278176692405876161 : Int) * 9870872568725000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G028082P00AtanReduced - ((q11EdgeS005G028082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (785278176692405876161) (9870872568725000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (39483490274900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3252996318873655876161 : Int) * (1 : Int) * (39483490274900000000000 : Int) = (3252996318873655876161 : Int) * 9870872568725000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082P00AtanReduced * ((q11EdgeS005G028082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (3252996318873655876161) (39483490274900000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (39483490274900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (39483490274900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 39483490274900000000000 + (3252996318873655876161 : Int) * 1) * (39483490274900000000000 : Int) = (42736486593773655876161 : Int) * 1 * 39483490274900000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G028082P00AtanReduced * ((q11EdgeS005G028082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (42736486593773655876161) (39483490274900000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (39483490274900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (42736486593773655876161 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (42736486593773655876161 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (785278176692405876161 : Int) * 39483490274900000000000 * (42736486593773655876161 : Int) = (3141112706769623504644 : Int) * 9870872568725000000000 * (42736486593773655876161 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G028082P00AtanReduced - ((q11EdgeS005G028082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G028082P00AtanReduced * ((q11EdgeS005G028082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3141112706769623504644) (42736486593773655876161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G028082P00AtanRatio = N3.frac (3141112706769623504644) (42736486593773655876161) := by simp only [q11EdgeS005G028082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (42736486593773655876161 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (42736486593773655876161 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3141112706769623504644 : Int) * 42736486593773655876161 = (3141112706769623504644 : Int) * 42736486593773655876161 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G028082P00AtanReduced - ((q11EdgeS005G028082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G028082P00AtanReduced * ((q11EdgeS005G028082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G028082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G028082P00AtanDown_exact : rdn q11EdgeS005G028082P00AtanRatio = q11EdgeS005G028082P00AtanDown := by
  have hBridge1 : q11EdgeS005G028082P00AtanRatio = N3.frac (3141112706769623504644) (42736486593773655876161) := by simp only [q11EdgeS005G028082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (42736486593773655876161 : Nat) := by decide +kernel
  have hInt3 : (80813614326 : Int) * 42736486593773655876161 ≤ (3141112706769623504644 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (3141112706769623504644 : Int) * 1099511627776 < ((80813614326 : Int)+1) * 42736486593773655876161 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G028082P00AtanRatio) = N3.frac (80813614326) 1099511627776 := root129_rdn_cert (80813614326 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G028082P00AtanDown = N3.frac (40406807163) (549755813888) := by simp only [q11EdgeS005G028082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (80813614326 : Int) * 549755813888 = (40406807163 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G028082P00AtanRatio) = q11EdgeS005G028082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G028082P00AtanUp_exact : rup q11EdgeS005G028082P00AtanRatio = q11EdgeS005G028082P00AtanUp := by
  have hBridge1 : q11EdgeS005G028082P00AtanRatio = N3.frac (3141112706769623504644) (42736486593773655876161) := by simp only [q11EdgeS005G028082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (42736486593773655876161 : Nat) := by decide +kernel
  have hInt3 : ((80813614327 : Int)-1) * 42736486593773655876161 < (3141112706769623504644 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (3141112706769623504644 : Int) * 1099511627776 ≤ (80813614327 : Int) * 42736486593773655876161 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G028082P00AtanRatio) = N3.frac (80813614327) 1099511627776 := root129_rup_cert (80813614327 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G028082P00AtanUp = N3.frac (80813614327) (1099511627776) := by simp only [q11EdgeS005G028082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (80813614327 : Int) * 1099511627776 = (80813614327 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G028082P00AtanRatio) = q11EdgeS005G028082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G028082P00AtanH0 : Rat := ((969122812860149348035416578150852764262127609382680336834202113143449236678256058850752697772012687746072860917827481333 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G028082P00AtanH1 : Rat := ((3201952121662501508695408906260130771999118774890793891779715699161165460590555926629210353710409 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G028082P00AtanH2 : Rat := ((2117569595808674747831993022139086380604788112145373139385473374659639493 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G028082P00AtanH3 : Rat := ((1000579242742555855558050270305407409484810625815 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G028082P00AtanH4 : Rat := ((3309851613354259417464863 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G028082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G028082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G028082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G028082P00AtanP1 : Rat := ((1632710065107868108569 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G028082P00AtanP2 : Rat := ((2665742156704538918117873622816253571227761 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G028082P00AtanP3 : Rat := ((4352384050233856487171628535644735444421124787873495098174784009 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G028082P00AtanP4 : Rat := ((7106181246031766525635270873986165006988083349114145747493568244582757500220937073121 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G028082P00AtanP5 : Rat := ((11602333644876836846292733566968643597991102183935313814201163199158975775100827315155528744555333119673849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G028082P00AtanP6 : Rat := ((18943246920730068989564340158722260091395450596001439174052486528157795849071264915680775789385223687657637720171125213802112081 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G028082P00AtanH6_exact : hsum (-q11EdgeS005G028082P00AtanDown ^ 2) 6 0 = q11EdgeS005G028082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G028082P00AtanDown = N3.frac (40406807163) (549755813888) := by simp only [q11EdgeS005G028082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40406807163 : Int) * (40406807163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1632710065107868108569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanDown) = N3.frac (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P00AtanDown ^ 2) = (q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanDown) := pow_two q11EdgeS005G028082P00AtanDown
  have hBridge8 : (q11EdgeS005G028082P00AtanDown ^ 2) = N3.frac (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P00AtanDown ^ 2)) = N3.frac (-1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G028082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G028082P00AtanH5_exact : hsum (-q11EdgeS005G028082P00AtanDown ^ 2) 5 1 = q11EdgeS005G028082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G028082P00AtanDown = N3.frac (40406807163) (549755813888) := by simp only [q11EdgeS005G028082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40406807163 : Int) * (40406807163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1632710065107868108569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanDown) = N3.frac (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P00AtanDown ^ 2) = (q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanDown) := pow_two q11EdgeS005G028082P00AtanDown
  have hBridge8 : (q11EdgeS005G028082P00AtanDown ^ 2) = N3.frac (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P00AtanDown ^ 2)) = N3.frac (-1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1632710065107868108569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P00AtanDown ^ 2)) * q11EdgeS005G028082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G028082P00AtanDown ^ 2)) * q11EdgeS005G028082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G028082P00AtanDown ^ 2)) * q11EdgeS005G028082P00AtanH6)) = q11EdgeS005G028082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P00AtanDown ^ 2) 5 0 q11EdgeS005G028082P00AtanH6 q11EdgeS005G028082P00AtanH5 q11EdgeS005G028082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c8dc2cb43861e7d6 : q11EdgeS005G028082P00AtanH4 = N3.frac (3309851613354259417464863) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G028082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P00AtanH4_exact : hsum (-q11EdgeS005G028082P00AtanDown ^ 2) 4 2 = q11EdgeS005G028082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G028082P00AtanDown = N3.frac (40406807163) (549755813888) := by simp only [q11EdgeS005G028082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40406807163 : Int) * (40406807163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1632710065107868108569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanDown) = N3.frac (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P00AtanDown ^ 2) = (q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanDown) := pow_two q11EdgeS005G028082P00AtanDown
  have hBridge8 : (q11EdgeS005G028082P00AtanDown ^ 2) = N3.frac (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P00AtanDown ^ 2)) = N3.frac (-1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P00AtanH4 = N3.frac (3309851613354259417464863) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c8dc2cb43861e7d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1632710065107868108569 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1632710065107868108569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P00AtanDown ^ 2)) * q11EdgeS005G028082P00AtanH5) = N3.frac (-1632710065107868108569) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1632710065107868108569 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3309851613354259417464863 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G028082P00AtanDown ^ 2)) * q11EdgeS005G028082P00AtanH5)) = N3.frac (3309851613354259417464863) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3309851613354259417464863 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3309851613354259417464863 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G028082P00AtanDown ^ 2)) * q11EdgeS005G028082P00AtanH5)) = q11EdgeS005G028082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P00AtanDown ^ 2) 4 1 q11EdgeS005G028082P00AtanH5 q11EdgeS005G028082P00AtanH4 q11EdgeS005G028082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_865bc2531a613209 : q11EdgeS005G028082P00AtanH3 = N3.frac (1000579242742555855558050270305407409484810625815) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G028082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P00AtanH3_exact : hsum (-q11EdgeS005G028082P00AtanDown ^ 2) 3 3 = q11EdgeS005G028082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G028082P00AtanDown = N3.frac (40406807163) (549755813888) := by simp only [q11EdgeS005G028082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40406807163 : Int) * (40406807163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1632710065107868108569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanDown) = N3.frac (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P00AtanDown ^ 2) = (q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanDown) := pow_two q11EdgeS005G028082P00AtanDown
  have hBridge8 : (q11EdgeS005G028082P00AtanDown ^ 2) = N3.frac (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P00AtanDown ^ 2)) = N3.frac (-1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P00AtanH3 = N3.frac (1000579242742555855558050270305407409484810625815) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_865bc2531a613209
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P00AtanH4 = N3.frac (3309851613354259417464863) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c8dc2cb43861e7d6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1632710065107868108569 : Int) * (3309851613354259417464863 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-600447560348557243854721741005309504091856783 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P00AtanDown ^ 2)) * q11EdgeS005G028082P00AtanH4) = N3.frac (-600447560348557243854721741005309504091856783) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-600447560348557243854721741005309504091856783 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1000579242742555855558050270305407409484810625815 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G028082P00AtanDown ^ 2)) * q11EdgeS005G028082P00AtanH4)) = N3.frac (1000579242742555855558050270305407409484810625815) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1000579242742555855558050270305407409484810625815 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1000579242742555855558050270305407409484810625815 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G028082P00AtanDown ^ 2)) * q11EdgeS005G028082P00AtanH4)) = q11EdgeS005G028082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P00AtanDown ^ 2) 3 2 q11EdgeS005G028082P00AtanH4 q11EdgeS005G028082P00AtanH3 q11EdgeS005G028082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ab10ad5b4683e916 : q11EdgeS005G028082P00AtanH2 = N3.frac (2117569595808674747831993022139086380604788112145373139385473374659639493) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G028082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P00AtanH2_exact : hsum (-q11EdgeS005G028082P00AtanDown ^ 2) 2 4 = q11EdgeS005G028082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G028082P00AtanDown = N3.frac (40406807163) (549755813888) := by simp only [q11EdgeS005G028082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40406807163 : Int) * (40406807163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1632710065107868108569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanDown) = N3.frac (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P00AtanDown ^ 2) = (q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanDown) := pow_two q11EdgeS005G028082P00AtanDown
  have hBridge8 : (q11EdgeS005G028082P00AtanDown ^ 2) = N3.frac (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P00AtanDown ^ 2)) = N3.frac (-1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P00AtanH2 = N3.frac (2117569595808674747831993022139086380604788112145373139385473374659639493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ab10ad5b4683e916
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P00AtanH3 = N3.frac (1000579242742555855558050270305407409484810625815) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_865bc2531a613209
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1632710065107868108569 : Int) * (1000579242742555855558050270305407409484810625815 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1633655800563779739582356688447491750030690256621183920916817254108735 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P00AtanDown ^ 2)) * q11EdgeS005G028082P00AtanH3) = N3.frac (-1633655800563779739582356688447491750030690256621183920916817254108735) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1633655800563779739582356688447491750030690256621183920916817254108735 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2117569595808674747831993022139086380604788112145373139385473374659639493 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G028082P00AtanDown ^ 2)) * q11EdgeS005G028082P00AtanH3)) = N3.frac (2117569595808674747831993022139086380604788112145373139385473374659639493) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2117569595808674747831993022139086380604788112145373139385473374659639493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2117569595808674747831993022139086380604788112145373139385473374659639493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G028082P00AtanDown ^ 2)) * q11EdgeS005G028082P00AtanH3)) = q11EdgeS005G028082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P00AtanDown ^ 2) 2 3 q11EdgeS005G028082P00AtanH3 q11EdgeS005G028082P00AtanH2 q11EdgeS005G028082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_48a5bb4cc9ca1424 : q11EdgeS005G028082P00AtanH1 = N3.frac (3201952121662501508695408906260130771999118774890793891779715699161165460590555926629210353710409) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G028082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P00AtanH1_exact : hsum (-q11EdgeS005G028082P00AtanDown ^ 2) 1 5 = q11EdgeS005G028082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G028082P00AtanDown = N3.frac (40406807163) (549755813888) := by simp only [q11EdgeS005G028082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40406807163 : Int) * (40406807163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1632710065107868108569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanDown) = N3.frac (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P00AtanDown ^ 2) = (q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanDown) := pow_two q11EdgeS005G028082P00AtanDown
  have hBridge8 : (q11EdgeS005G028082P00AtanDown ^ 2) = N3.frac (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P00AtanDown ^ 2)) = N3.frac (-1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P00AtanH1 = N3.frac (3201952121662501508695408906260130771999118774890793891779715699161165460590555926629210353710409) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_48a5bb4cc9ca1424
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P00AtanH2 = N3.frac (2117569595808674747831993022139086380604788112145373139385473374659639493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ab10ad5b4683e916
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1632710065107868108569 : Int) * (2117569595808674747831993022139086380604788112145373139385473374659639493 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-3457377192643223302159735511307404284201607728213646007817447950906557961411841851253324115517 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P00AtanDown ^ 2)) * q11EdgeS005G028082P00AtanH2) = N3.frac (-3457377192643223302159735511307404284201607728213646007817447950906557961411841851253324115517) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-3457377192643223302159735511307404284201607728213646007817447950906557961411841851253324115517 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3201952121662501508695408906260130771999118774890793891779715699161165460590555926629210353710409 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G028082P00AtanDown ^ 2)) * q11EdgeS005G028082P00AtanH2)) = N3.frac (3201952121662501508695408906260130771999118774890793891779715699161165460590555926629210353710409) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3201952121662501508695408906260130771999118774890793891779715699161165460590555926629210353710409 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3201952121662501508695408906260130771999118774890793891779715699161165460590555926629210353710409 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G028082P00AtanDown ^ 2)) * q11EdgeS005G028082P00AtanH2)) = q11EdgeS005G028082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P00AtanDown ^ 2) 1 4 q11EdgeS005G028082P00AtanH2 q11EdgeS005G028082P00AtanH1 q11EdgeS005G028082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a6b2a5141edd7ca4 : q11EdgeS005G028082P00AtanH0 = N3.frac (969122812860149348035416578150852764262127609382680336834202113143449236678256058850752697772012687746072860917827481333) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G028082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P00AtanH0_exact : hsum (-q11EdgeS005G028082P00AtanDown ^ 2) 0 6 = q11EdgeS005G028082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G028082P00AtanDown = N3.frac (40406807163) (549755813888) := by simp only [q11EdgeS005G028082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40406807163 : Int) * (40406807163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1632710065107868108569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanDown) = N3.frac (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P00AtanDown ^ 2) = (q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanDown) := pow_two q11EdgeS005G028082P00AtanDown
  have hBridge8 : (q11EdgeS005G028082P00AtanDown ^ 2) = N3.frac (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P00AtanDown ^ 2)) = N3.frac (-1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P00AtanH0 = N3.frac (969122812860149348035416578150852764262127609382680336834202113143449236678256058850752697772012687746072860917827481333) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a6b2a5141edd7ca4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P00AtanH1 = N3.frac (3201952121662501508695408906260130771999118774890793891779715699161165460590555926629210353710409) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_48a5bb4cc9ca1424
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1632710065107868108569 : Int) * (3201952121662501508695408906260130771999118774890793891779715699161165460590555926629210353710409 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-1742619819010619755138969916685879895037166241588269064043836337165347771435210614494822748351633643402452763332464907 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P00AtanDown ^ 2)) * q11EdgeS005G028082P00AtanH1) = N3.frac (-1742619819010619755138969916685879895037166241588269064043836337165347771435210614494822748351633643402452763332464907) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-1742619819010619755138969916685879895037166241588269064043836337165347771435210614494822748351633643402452763332464907 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (969122812860149348035416578150852764262127609382680336834202113143449236678256058850752697772012687746072860917827481333 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G028082P00AtanDown ^ 2)) * q11EdgeS005G028082P00AtanH1)) = N3.frac (969122812860149348035416578150852764262127609382680336834202113143449236678256058850752697772012687746072860917827481333) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (969122812860149348035416578150852764262127609382680336834202113143449236678256058850752697772012687746072860917827481333 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (969122812860149348035416578150852764262127609382680336834202113143449236678256058850752697772012687746072860917827481333 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G028082P00AtanDown ^ 2)) * q11EdgeS005G028082P00AtanH1)) = q11EdgeS005G028082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P00AtanDown ^ 2) 0 5 q11EdgeS005G028082P00AtanH1 q11EdgeS005G028082P00AtanH0 q11EdgeS005G028082P00AtanH1_exact hBridge33
theorem q11EdgeS005G028082P00AtanP0_exact : (q11EdgeS005G028082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G028082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G028082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G028082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a9c7bd0538769e5d : q11EdgeS005G028082P00AtanP1 = N3.frac (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G028082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P00AtanP1_exact : (q11EdgeS005G028082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G028082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G028082P00AtanP1 = N3.frac (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a9c7bd0538769e5d
  have hBridge2 : q11EdgeS005G028082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P00AtanDown = N3.frac (40406807163) (549755813888) := by simp only [q11EdgeS005G028082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40406807163 : Int) * (40406807163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1632710065107868108569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanDown) = N3.frac (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P00AtanDown ^ 2) = (q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanDown) := pow_two q11EdgeS005G028082P00AtanDown
  have hBridge10 : (q11EdgeS005G028082P00AtanDown ^ 2) = N3.frac (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1632710065107868108569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1632710065107868108569 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P00AtanP0 * (q11EdgeS005G028082P00AtanDown ^ 2)) = N3.frac (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1632710065107868108569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1632710065107868108569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P00AtanP0 * (q11EdgeS005G028082P00AtanDown ^ 2)) = q11EdgeS005G028082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P00AtanDown ^ 2) 0 q11EdgeS005G028082P00AtanP0 q11EdgeS005G028082P00AtanP1 q11EdgeS005G028082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f3153aff5eb167ac : q11EdgeS005G028082P00AtanP2 = N3.frac (2665742156704538918117873622816253571227761) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G028082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P00AtanP2_exact : (q11EdgeS005G028082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G028082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G028082P00AtanP2 = N3.frac (2665742156704538918117873622816253571227761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f3153aff5eb167ac
  have hBridge2 : q11EdgeS005G028082P00AtanP1 = N3.frac (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a9c7bd0538769e5d
  have hBridge3 : q11EdgeS005G028082P00AtanDown = N3.frac (40406807163) (549755813888) := by simp only [q11EdgeS005G028082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40406807163 : Int) * (40406807163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1632710065107868108569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanDown) = N3.frac (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P00AtanDown ^ 2) = (q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanDown) := pow_two q11EdgeS005G028082P00AtanDown
  have hBridge10 : (q11EdgeS005G028082P00AtanDown ^ 2) = N3.frac (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1632710065107868108569 : Int) * (1632710065107868108569 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2665742156704538918117873622816253571227761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P00AtanP1 * (q11EdgeS005G028082P00AtanDown ^ 2)) = N3.frac (2665742156704538918117873622816253571227761) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2665742156704538918117873622816253571227761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2665742156704538918117873622816253571227761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P00AtanP1 * (q11EdgeS005G028082P00AtanDown ^ 2)) = q11EdgeS005G028082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P00AtanDown ^ 2) 1 q11EdgeS005G028082P00AtanP1 q11EdgeS005G028082P00AtanP2 q11EdgeS005G028082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_41bc3a6f5a55f16f : q11EdgeS005G028082P00AtanP3 = N3.frac (4352384050233856487171628535644735444421124787873495098174784009) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G028082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P00AtanP3_exact : (q11EdgeS005G028082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G028082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G028082P00AtanP3 = N3.frac (4352384050233856487171628535644735444421124787873495098174784009) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_41bc3a6f5a55f16f
  have hBridge2 : q11EdgeS005G028082P00AtanP2 = N3.frac (2665742156704538918117873622816253571227761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f3153aff5eb167ac
  have hBridge3 : q11EdgeS005G028082P00AtanDown = N3.frac (40406807163) (549755813888) := by simp only [q11EdgeS005G028082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40406807163 : Int) * (40406807163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1632710065107868108569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanDown) = N3.frac (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P00AtanDown ^ 2) = (q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanDown) := pow_two q11EdgeS005G028082P00AtanDown
  have hBridge10 : (q11EdgeS005G028082P00AtanDown ^ 2) = N3.frac (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2665742156704538918117873622816253571227761 : Int) * (1632710065107868108569 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (4352384050233856487171628535644735444421124787873495098174784009 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P00AtanP2 * (q11EdgeS005G028082P00AtanDown ^ 2)) = N3.frac (4352384050233856487171628535644735444421124787873495098174784009) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4352384050233856487171628535644735444421124787873495098174784009 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (4352384050233856487171628535644735444421124787873495098174784009 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P00AtanP2 * (q11EdgeS005G028082P00AtanDown ^ 2)) = q11EdgeS005G028082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P00AtanDown ^ 2) 2 q11EdgeS005G028082P00AtanP2 q11EdgeS005G028082P00AtanP3 q11EdgeS005G028082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7ae5abcd5a83d621 : q11EdgeS005G028082P00AtanP4 = N3.frac (7106181246031766525635270873986165006988083349114145747493568244582757500220937073121) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G028082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P00AtanP4_exact : (q11EdgeS005G028082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G028082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G028082P00AtanP4 = N3.frac (7106181246031766525635270873986165006988083349114145747493568244582757500220937073121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7ae5abcd5a83d621
  have hBridge2 : q11EdgeS005G028082P00AtanP3 = N3.frac (4352384050233856487171628535644735444421124787873495098174784009) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_41bc3a6f5a55f16f
  have hBridge3 : q11EdgeS005G028082P00AtanDown = N3.frac (40406807163) (549755813888) := by simp only [q11EdgeS005G028082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40406807163 : Int) * (40406807163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1632710065107868108569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanDown) = N3.frac (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P00AtanDown ^ 2) = (q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanDown) := pow_two q11EdgeS005G028082P00AtanDown
  have hBridge10 : (q11EdgeS005G028082P00AtanDown ^ 2) = N3.frac (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4352384050233856487171628535644735444421124787873495098174784009 : Int) * (1632710065107868108569 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (7106181246031766525635270873986165006988083349114145747493568244582757500220937073121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P00AtanP3 * (q11EdgeS005G028082P00AtanDown ^ 2)) = N3.frac (7106181246031766525635270873986165006988083349114145747493568244582757500220937073121) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7106181246031766525635270873986165006988083349114145747493568244582757500220937073121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (7106181246031766525635270873986165006988083349114145747493568244582757500220937073121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P00AtanP3 * (q11EdgeS005G028082P00AtanDown ^ 2)) = q11EdgeS005G028082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P00AtanDown ^ 2) 3 q11EdgeS005G028082P00AtanP3 q11EdgeS005G028082P00AtanP4 q11EdgeS005G028082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_24add067a82e2428 : q11EdgeS005G028082P00AtanP5 = N3.frac (11602333644876836846292733566968643597991102183935313814201163199158975775100827315155528744555333119673849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G028082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P00AtanP5_exact : (q11EdgeS005G028082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G028082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G028082P00AtanP5 = N3.frac (11602333644876836846292733566968643597991102183935313814201163199158975775100827315155528744555333119673849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_24add067a82e2428
  have hBridge2 : q11EdgeS005G028082P00AtanP4 = N3.frac (7106181246031766525635270873986165006988083349114145747493568244582757500220937073121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7ae5abcd5a83d621
  have hBridge3 : q11EdgeS005G028082P00AtanDown = N3.frac (40406807163) (549755813888) := by simp only [q11EdgeS005G028082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40406807163 : Int) * (40406807163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1632710065107868108569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanDown) = N3.frac (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P00AtanDown ^ 2) = (q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanDown) := pow_two q11EdgeS005G028082P00AtanDown
  have hBridge10 : (q11EdgeS005G028082P00AtanDown ^ 2) = N3.frac (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7106181246031766525635270873986165006988083349114145747493568244582757500220937073121 : Int) * (1632710065107868108569 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (11602333644876836846292733566968643597991102183935313814201163199158975775100827315155528744555333119673849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P00AtanP4 * (q11EdgeS005G028082P00AtanDown ^ 2)) = N3.frac (11602333644876836846292733566968643597991102183935313814201163199158975775100827315155528744555333119673849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11602333644876836846292733566968643597991102183935313814201163199158975775100827315155528744555333119673849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (11602333644876836846292733566968643597991102183935313814201163199158975775100827315155528744555333119673849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P00AtanP4 * (q11EdgeS005G028082P00AtanDown ^ 2)) = q11EdgeS005G028082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P00AtanDown ^ 2) 4 q11EdgeS005G028082P00AtanP4 q11EdgeS005G028082P00AtanP5 q11EdgeS005G028082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c005d2a28a5d5042 : q11EdgeS005G028082P00AtanP6 = N3.frac (18943246920730068989564340158722260091395450596001439174052486528157795849071264915680775789385223687657637720171125213802112081) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G028082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P00AtanP6_exact : (q11EdgeS005G028082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G028082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G028082P00AtanP6 = N3.frac (18943246920730068989564340158722260091395450596001439174052486528157795849071264915680775789385223687657637720171125213802112081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c005d2a28a5d5042
  have hBridge2 : q11EdgeS005G028082P00AtanP5 = N3.frac (11602333644876836846292733566968643597991102183935313814201163199158975775100827315155528744555333119673849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_24add067a82e2428
  have hBridge3 : q11EdgeS005G028082P00AtanDown = N3.frac (40406807163) (549755813888) := by simp only [q11EdgeS005G028082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40406807163 : Int) * (40406807163 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1632710065107868108569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanDown) = N3.frac (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P00AtanDown ^ 2) = (q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanDown) := pow_two q11EdgeS005G028082P00AtanDown
  have hBridge10 : (q11EdgeS005G028082P00AtanDown ^ 2) = N3.frac (1632710065107868108569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11602333644876836846292733566968643597991102183935313814201163199158975775100827315155528744555333119673849 : Int) * (1632710065107868108569 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (18943246920730068989564340158722260091395450596001439174052486528157795849071264915680775789385223687657637720171125213802112081 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P00AtanP5 * (q11EdgeS005G028082P00AtanDown ^ 2)) = N3.frac (18943246920730068989564340158722260091395450596001439174052486528157795849071264915680775789385223687657637720171125213802112081) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18943246920730068989564340158722260091395450596001439174052486528157795849071264915680775789385223687657637720171125213802112081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (18943246920730068989564340158722260091395450596001439174052486528157795849071264915680775789385223687657637720171125213802112081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P00AtanP5 * (q11EdgeS005G028082P00AtanDown ^ 2)) = q11EdgeS005G028082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P00AtanDown ^ 2) 5 q11EdgeS005G028082P00AtanP5 q11EdgeS005G028082P00AtanP6 q11EdgeS005G028082P00AtanP5_exact hBridge19
def q11EdgeS005G028082P00AtanSeries : QI := ⟨((153856683259098647500985037712999358995313866054342927347377766566727324334197073247839918129913588668835114092609368746935181872656723594582226403914422933 : Rat) / (5005 * 2 ^ 507)), ((153856683261006506356324463531640664517331921208410984146526902040877692149473524022445747547119574295519070246707896634350454576149434244020087614662763883 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G028082P00AtanShifted : QI := ⟨((63666615811876591531291048121896685783395058202117583717543894808028331435419403229911220600365678628510282608768621195616434068250584816458595814963725811315368940774533 : Rat) / (477313995361328125 * 2 ^ 507)), ((63666615812058539130657575272692286119205581697679118889138636113847311258412262339667694497142199075322415678569366431621221589053242021775191950791310362784348659538811 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G028082P00AtanPositive : QI := ⟨((63666615811876591531291048121896685783395058202117583717543894808028331435419403229911220600365678628510282608768621195616434068250584816458595814963725811315368940774533 : Rat) / (477313995361328125 * 2 ^ 507)), ((63666615812058539130657575272692286119205581697679118889138636113847311258412262339667694497142199075322415678569366431621221589053242021775191950791310362784348659538811 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G028082P00AtanValue : QI := ⟨((-87506362379 : Rat) / 274877906944), ((-175012724757 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_fe5458786779ff07 : q11EdgeS005G028082P00AtanSeries.lo = N3.frac (153856683259098647500985037712999358995313866054342927347377766566727324334197073247839918129913588668835114092609368746935181872656723594582226403914422933) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_69d15c678bd743bb : q11EdgeS005G028082P00AtanSeries.hi = N3.frac (153856683261006506356324463531640664517331921208410984146526902040877692149473524022445747547119574295519070246707896634350454576149434244020087614662763883) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P00AtanSeries_exact : atser q11EdgeS005G028082P00AtanRatio = q11EdgeS005G028082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G028082P00AtanRatio q11EdgeS005G028082P00AtanDown q11EdgeS005G028082P00AtanUp q11EdgeS005G028082P00AtanH0 q11EdgeS005G028082P00AtanP6 q11EdgeS005G028082P00AtanSeries
    q11EdgeS005G028082P00AtanDown_exact q11EdgeS005G028082P00AtanUp_exact q11EdgeS005G028082P00AtanH0_exact q11EdgeS005G028082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P00AtanDown = N3.frac (40406807163) (549755813888) := by simp only [q11EdgeS005G028082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082P00AtanUp = N3.frac (80813614327) (1099511627776) := by simp only [q11EdgeS005G028082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G028082P00AtanH0 = N3.frac (969122812860149348035416578150852764262127609382680336834202113143449236678256058850752697772012687746072860917827481333) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a6b2a5141edd7ca4
  have hBridge7 : q11EdgeS005G028082P00AtanP6 = N3.frac (18943246920730068989564340158722260091395450596001439174052486528157795849071264915680775789385223687657637720171125213802112081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c005d2a28a5d5042
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (40406807163 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G028082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (40406807163 : Int) * (969122812860149348035416578150852764262127609382680336834202113143449236678256058850752697772012687746072860917827481333 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (39159158616504191193447250567714826769545288296424153842531490688754461063137839245118743656275736412144899201654374227124513188279 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanH0) = N3.frac (39159158616504191193447250567714826769545288296424153842531490688754461063137839245118743656275736412144899201654374227124513188279) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (40406807163 : Int) * (18943246920730068989564340158722260091395450596001439174052486528157795849071264915680775789385223687657637720171125213802112081 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (765436125367033444837012552174827175988546727808123571576412816383927426508544454092400562187927835868801910523069611874829088899079636203 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanP6) = N3.frac (765436125367033444837012552174827175988546727808123571576412816383927426508544454092400562187927835868801910523069611874829088899079636203) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (765436125367033444837012552174827175988546727808123571576412816383927426508544454092400562187927835868801910523069611874829088899079636203 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (765436125367033444837012552174827175988546727808123571576412816383927426508544454092400562187927835868801910523069611874829088899079636203 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanP6) / (13 : Rat)) = N3.frac (765436125367033444837012552174827175988546727808123571576412816383927426508544454092400562187927835868801910523069611874829088899079636203) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((39159158616504191193447250567714826769545288296424153842531490688754461063137839245118743656275736412144899201654374227124513188279 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (765436125367033444837012552174827175988546727808123571576412816383927426508544454092400562187927835868801910523069611874829088899079636203 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (153856683259098647500985037712999358995313866054342927347377766566727324334197073247839918129913588668835114092609368746935181872656723594582226403914422933 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanH0) - ((q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanP6) / (13 : Rat))) = N3.frac (153856683259098647500985037712999358995313866054342927347377766566727324334197073247839918129913588668835114092609368746935181872656723594582226403914422933) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((39159158616504191193447250567714826769545288296424153842531490688754461063137839245118743656275736412144899201654374227124513188279 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (765436125367033444837012552174827175988546727808123571576412816383927426508544454092400562187927835868801910523069611874829088899079636203 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (153856683259099236886801570328751883494979040671268438528358178821877438172065688871958329709143239817267998797042987724406284636257867212980678695234299243 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanH0) + ((q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanP6) / (13 : Rat))) = N3.frac (153856683259099236886801570328751883494979040671268438528358178821877438172065688871958329709143239817267998797042987724406284636257867212980678695234299243) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((80813614327 : Int) * 549755813888 - (40406807163 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G028082P00AtanUp - q11EdgeS005G028082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((153856683259099236886801570328751883494979040671268438528358178821877438172065688871958329709143239817267998797042987724406284636257867212980678695234299243 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (153856683261006506356324463531640664517331921208410984146526902040877692149473524022445747547119574295519070246707896634350454576149434244020087614662763883 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanH0) + ((q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G028082P00AtanUp - q11EdgeS005G028082P00AtanDown)) = N3.frac (153856683261006506356324463531640664517331921208410984146526902040877692149473524022445747547119574295519070246707896634350454576149434244020087614662763883) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G028082P00AtanSeries.lo = N3.frac (153856683259098647500985037712999358995313866054342927347377766566727324334197073247839918129913588668835114092609368746935181872656723594582226403914422933) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe5458786779ff07
  have hBridge52 : q11EdgeS005G028082P00AtanSeries.hi = N3.frac (153856683261006506356324463531640664517331921208410984146526902040877692149473524022445747547119574295519070246707896634350454576149434244020087614662763883) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_69d15c678bd743bb
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (153856683259098647500985037712999358995313866054342927347377766566727324334197073247839918129913588668835114092609368746935181872656723594582226403914422933 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (153856683259098647500985037712999358995313866054342927347377766566727324334197073247839918129913588668835114092609368746935181872656723594582226403914422933 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanH0) - ((q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanP6) / (13 : Rat))) = q11EdgeS005G028082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (153856683261006506356324463531640664517331921208410984146526902040877692149473524022445747547119574295519070246707896634350454576149434244020087614662763883 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (153856683261006506356324463531640664517331921208410984146526902040877692149473524022445747547119574295519070246707896634350454576149434244020087614662763883 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanH0) + ((q11EdgeS005G028082P00AtanDown * q11EdgeS005G028082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G028082P00AtanUp - q11EdgeS005G028082P00AtanDown)) = q11EdgeS005G028082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_78c91133bcc267b1 : q11EdgeS005G028082P00AtanShifted.lo = N3.frac (63666615811876591531291048121896685783395058202117583717543894808028331435419403229911220600365678628510282608768621195616434068250584816458595814963725811315368940774533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0be04817d5be1586 : q11EdgeS005G028082P00AtanShifted.hi = N3.frac (63666615812058539130657575272692286119205581697679118889138636113847311258412262339667694497142199075322415678569366431621221589053242021775191950791310362784348659538811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P00AtanShifted_exact : atanS q11EdgeS005G028082P00AtanReduced = q11EdgeS005G028082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G028082P00AtanReduced q11EdgeS005G028082P00AtanRatio q11EdgeS005G028082P00AtanIndex q11EdgeS005G028082P00AtanSeries q11EdgeS005G028082P00AtanShifted
    q11EdgeS005G028082P00AtanIndex_exact q11EdgeS005G028082P00AtanRatio_exact q11EdgeS005G028082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G028082P00AtanSeries.lo = N3.frac (153856683259098647500985037712999358995313866054342927347377766566727324334197073247839918129913588668835114092609368746935181872656723594582226403914422933) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe5458786779ff07
  have hBridge9 : q11EdgeS005G028082P00AtanSeries.hi = N3.frac (153856683261006506356324463531640664517331921208410984146526902040877692149473524022445747547119574295519070246707896634350454576149434244020087614662763883) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_69d15c678bd743bb
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (153856683259098647500985037712999358995313866054342927347377766566727324334197073247839918129913588668835114092609368746935181872656723594582226403914422933 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (63666615811876591531291048121896685783395058202117583717543894808028331435419403229911220600365678628510282608768621195616434068250584816458595814963725811315368940774533 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G028082P00AtanSeries.lo) = N3.frac (63666615811876591531291048121896685783395058202117583717543894808028331435419403229911220600365678628510282608768621195616434068250584816458595814963725811315368940774533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (153856683261006506356324463531640664517331921208410984146526902040877692149473524022445747547119574295519070246707896634350454576149434244020087614662763883 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (63666615812058539130657575272692286119205581697679118889138636113847311258412262339667694497142199075322415678569366431621221589053242021775191950791310362784348659538811 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G028082P00AtanSeries.hi) = N3.frac (63666615812058539130657575272692286119205581697679118889138636113847311258412262339667694497142199075322415678569366431621221589053242021775191950791310362784348659538811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G028082P00AtanShifted.lo = N3.frac (63666615811876591531291048121896685783395058202117583717543894808028331435419403229911220600365678628510282608768621195616434068250584816458595814963725811315368940774533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_78c91133bcc267b1
  have hBridge21 : q11EdgeS005G028082P00AtanShifted.hi = N3.frac (63666615812058539130657575272692286119205581697679118889138636113847311258412262339667694497142199075322415678569366431621221589053242021775191950791310362784348659538811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0be04817d5be1586
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (63666615811876591531291048121896685783395058202117583717543894808028331435419403229911220600365678628510282608768621195616434068250584816458595814963725811315368940774533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (63666615811876591531291048121896685783395058202117583717543894808028331435419403229911220600365678628510282608768621195616434068250584816458595814963725811315368940774533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G028082P00AtanSeries.lo) = q11EdgeS005G028082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (63666615812058539130657575272692286119205581697679118889138636113847311258412262339667694497142199075322415678569366431621221589053242021775191950791310362784348659538811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (63666615812058539130657575272692286119205581697679118889138636113847311258412262339667694497142199075322415678569366431621221589053242021775191950791310362784348659538811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G028082P00AtanSeries.hi) = q11EdgeS005G028082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G028082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8d9a5e979c3438ff : q11EdgeS005G028082P00AtanPositive.lo = N3.frac (63666615811876591531291048121896685783395058202117583717543894808028331435419403229911220600365678628510282608768621195616434068250584816458595814963725811315368940774533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2cec872d7a380bb8 : q11EdgeS005G028082P00AtanPositive.hi = N3.frac (63666615812058539130657575272692286119205581697679118889138636113847311258412262339667694497142199075322415678569366431621221589053242021775191950791310362784348659538811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P00AtanPositive_exact : atanP q11EdgeS005G028082P00AtanMagnitude = q11EdgeS005G028082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G028082P00AtanMagnitude q11EdgeS005G028082P00AtanReduced q11EdgeS005G028082P00AtanShifted q11EdgeS005G028082P00AtanPositive
    q11EdgeS005G028082P00AtanReduced_exact q11EdgeS005G028082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P00AtanMagnitude = N3.frac (3252996318873655876161) (9870872568725000000000) := by simp only [q11EdgeS005G028082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (3252996318873655876161 : Int) * 1 ≤ (1 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G028082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082P00AtanShifted.lo = N3.frac (63666615811876591531291048121896685783395058202117583717543894808028331435419403229911220600365678628510282608768621195616434068250584816458595814963725811315368940774533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_78c91133bcc267b1
  have hBridge10 : q11EdgeS005G028082P00AtanShifted.hi = N3.frac (63666615812058539130657575272692286119205581697679118889138636113847311258412262339667694497142199075322415678569366431621221589053242021775191950791310362784348659538811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0be04817d5be1586
  have hBridge11 : q11EdgeS005G028082P00AtanPositive.lo = N3.frac (63666615811876591531291048121896685783395058202117583717543894808028331435419403229911220600365678628510282608768621195616434068250584816458595814963725811315368940774533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8d9a5e979c3438ff
  have hBridge12 : q11EdgeS005G028082P00AtanPositive.hi = N3.frac (63666615812058539130657575272692286119205581697679118889138636113847311258412262339667694497142199075322415678569366431621221589053242021775191950791310362784348659538811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2cec872d7a380bb8
  have hInt13 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (63666615811876591531291048121896685783395058202117583717543894808028331435419403229911220600365678628510282608768621195616434068250584816458595814963725811315368940774533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (63666615811876591531291048121896685783395058202117583717543894808028331435419403229911220600365678628510282608768621195616434068250584816458595814963725811315368940774533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G028082P00AtanShifted.lo = q11EdgeS005G028082P00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (63666615812058539130657575272692286119205581697679118889138636113847311258412262339667694497142199075322415678569366431621221589053242021775191950791310362784348659538811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (63666615812058539130657575272692286119205581697679118889138636113847311258412262339667694497142199075322415678569366431621221589053242021775191950791310362784348659538811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G028082P00AtanShifted.hi = q11EdgeS005G028082P00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G028082P00AtanValue_exact : atanI q11EdgeS005G028082P00AtanArgument = q11EdgeS005G028082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G028082P00AtanArgument q11EdgeS005G028082P00AtanMagnitude q11EdgeS005G028082P00AtanPositive q11EdgeS005G028082P00AtanValue
    q11EdgeS005G028082P00AtanMagnitude_exact q11EdgeS005G028082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P00AtanArgument = N3.frac (-3252996318873655876161) (9870872568725000000000) := by simp only [q11EdgeS005G028082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-3252996318873655876161 : Int) * 1 < (0 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G028082P00AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082P00AtanPositive.lo = N3.frac (63666615811876591531291048121896685783395058202117583717543894808028331435419403229911220600365678628510282608768621195616434068250584816458595814963725811315368940774533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8d9a5e979c3438ff
  have hBridge10 : q11EdgeS005G028082P00AtanPositive.hi = N3.frac (63666615812058539130657575272692286119205581697679118889138636113847311258412262339667694497142199075322415678569366431621221589053242021775191950791310362784348659538811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2cec872d7a380bb8
  have hBridge11 : (-q11EdgeS005G028082P00AtanPositive.hi) = N3.frac (-63666615812058539130657575272692286119205581697679118889138636113847311258412262339667694497142199075322415678569366431621221589053242021775191950791310362784348659538811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (63666615812058539130657575272692286119205581697679118889138636113847311258412262339667694497142199075322415678569366431621221589053242021775191950791310362784348659538811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-350025449516 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (-63666615812058539130657575272692286119205581697679118889138636113847311258412262339667694497142199075322415678569366431621221589053242021775191950791310362784348659538811 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 46410825132680477248972431655797399306910436360303730303573636811322429432335671696747323881237810898390317269401977233993490407224736143808784271187713694558287942385664 rfl
  have hInt14 : (-63666615812058539130657575272692286119205581697679118889138636113847311258412262339667694497142199075322415678569366431621221589053242021775191950791310362784348659538811 : Int) * 1099511627776 < ((-350025449516 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 153580873994763249062258213273672006904567755051384981505067394650117385643413792990639966305421738741992835245959816655180488706693188566053389564076286305441712057614335 rfl
  have hBridge15 : (rdn (-q11EdgeS005G028082P00AtanPositive.hi)) = N3.frac (-350025449516) 1099511627776 := root129_rdn_cert (-350025449516 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G028082P00AtanPositive.lo) = N3.frac (-63666615811876591531291048121896685783395058202117583717543894808028331435419403229911220600365678628510282608768621195616434068250584816458595814963725811315368940774533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (63666615811876591531291048121896685783395058202117583717543894808028331435419403229911220600365678628510282608768621195616434068250584816458595814963725811315368940774533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-350025449514 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (-63666615811876591531291048121896685783395058202117583717543894808028331435419403229911220600365678628510282608768621195616434068250584816458595814963725811315368940774533 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 46472627154662524957111725412488906010989292642224509457582931324461486149157064208165829466333522901344387171541393271560597177092470165325693503852456243000282963771391 rfl
  have hInt19 : (-63666615811876591531291048121896685783395058202117583717543894808028331435419403229911220600365678628510282608768621195616434068250584816458595814963725811315368940774533 : Int) * 1099511627776 ≤ (-350025449514 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 153519071972781201354118919516980500200488898769464202351058100136978328926592400479221460720326026739038765343820400617613381936825454544536480331411543756999717036228608 rfl
  have hBridge20 : (rup (-q11EdgeS005G028082P00AtanPositive.lo)) = N3.frac (-350025449514) 1099511627776 := root129_rup_cert (-350025449514 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G028082P00AtanValue.lo = N3.frac (-87506362379) (274877906944) := by simp only [q11EdgeS005G028082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G028082P00AtanValue.hi = N3.frac (-175012724757) (549755813888) := by simp only [q11EdgeS005G028082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-350025449516 : Int) * 274877906944 = (-87506362379 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G028082P00AtanPositive.hi)) = q11EdgeS005G028082P00AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-350025449514 : Int) * 549755813888 = (-175012724757 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G028082P00AtanPositive.lo)) = q11EdgeS005G028082P00AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G028082P00 : EV := ⟨⟨((104889355373 : Rat) / 1099511627776), ((6555584711 : Rat) / 68719476736)⟩, ⟨((-482175878451 : Rat) / 1099511627776), ((-964351756899 : Rat) / 2199023255552)⟩, ⟨((-87506362379 : Rat) / 274877906944), ((-175012724757 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G028082P00AtU_exact : edge q11EdgeS005G028082P00U q11EdgeS005G028082Y = q11EdgeS005G028082P00 := by
  refine q11Edge082_exact q11EdgeS005G028082P00U q11EdgeS005G028082Y q11EdgeS005G028082P00LogArgument q11EdgeS005G028082P00AtanArgument q11EdgeS005G028082P00LogValue q11EdgeS005G028082P00AtanValue q11EdgeS005G028082P00
    q11EdgeS005G028082P00LogArgument_exact q11EdgeS005G028082P00AtanArgument_exact q11EdgeS005G028082P00LogValue_exact q11EdgeS005G028082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P00U = N3.frac (-3252996318873655876161) (16113808892737770805000) := by simp only [q11EdgeS005G028082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-3252996318873655876161 : Int) * 1 < (0 : Int) * 16113808892737770805000 := by decide +kernel
  have hBridge19 : q11EdgeS005G028082P00U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (3222761778547554161 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 3222761778547554161 ≤ (1974174513745000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G028082P00LogValue.lo = N3.frac (-482175878451) (549755813888) := by simp only [q11EdgeS005G028082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G028082P00LogValue.hi = N3.frac (-964351756899) (1099511627776) := by simp only [q11EdgeS005G028082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-482175878451 : Int) * (1099511627776 : Int) = (-482175878451 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P00LogValue.lo) = N3.frac (-482175878451) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-964351756899 : Int) * (2199023255552 : Int) = (-964351756899 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P00LogValue.hi) = N3.frac (-964351756899) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G028082P00AtanValue.lo = N3.frac (-87506362379) (274877906944) := by simp only [q11EdgeS005G028082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G028082P00AtanValue.hi = N3.frac (-175012724757) (549755813888) := by simp only [q11EdgeS005G028082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-964351756899 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3163375012451 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P00LogValue.hi) - (1 : Rat)) = N3.frac (-3163375012451) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (35434640490650981125846319759360000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-3252996318873655876161 : Int) * (-3163375012451 : Int) * (35434640490650981125846319759360000 : Int) = (10290447270720008323546692689080611 : Int) * 16113808892737770805000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P00LogValue.hi) - (1 : Rat))) = N3.frac (10290447270720008323546692689080611) (35434640490650981125846319759360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (13841656441660539502283718656 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1974174513745000000 : Int) * (-87506362379 : Int) * (13841656441660539502283718656 : Int) = (-2699262974986813849989921875 : Int) * 3222761778547554161 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G028082Y * q11EdgeS005G028082P00AtanValue.lo) = N3.frac (-2699262974986813849989921875) (13841656441660539502283718656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (35434640490650981125846319759360000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (13841656441660539502283718656 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (35434640490650981125846319759360000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((10290447270720008323546692689080611 : Int) * 13841656441660539502283718656 + (-2699262974986813849989921875 : Int) * 35434640490650981125846319759360000) * (35434640490650981125846319759360000 : Int) = (3380334054753764867572492689080611 : Int) * 35434640490650981125846319759360000 * 13841656441660539502283718656 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P00AtanValue.lo)) = N3.frac (3380334054753764867572492689080611) (35434640490650981125846319759360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-482175878451 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1581687506227 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P00LogValue.lo) - (1 : Rat)) = N3.frac (-1581687506227) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (17717320245325490562923159879680000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-3252996318873655876161 : Int) * (-1581687506227 : Int) * (17717320245325490562923159879680000 : Int) = (5145223635364883656251656828354547 : Int) * 16113808892737770805000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P00LogValue.lo) - (1 : Rat))) = N3.frac (5145223635364883656251656828354547) (17717320245325490562923159879680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (27683312883321079004567437312 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1974174513745000000 : Int) * (-175012724757 : Int) * (27683312883321079004567437312 : Int) = (-5398525949942781223202578125 : Int) * 3222761778547554161 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G028082Y * q11EdgeS005G028082P00AtanValue.hi) = N3.frac (-5398525949942781223202578125) (27683312883321079004567437312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17717320245325490562923159879680000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (27683312883321079004567437312 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (17717320245325490562923159879680000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((5145223635364883656251656828354547 : Int) * 27683312883321079004567437312 + (-5398525949942781223202578125 : Int) * 17717320245325490562923159879680000) * (17717320245325490562923159879680000 : Int) = (1690167027401503673402006828354547 : Int) * 17717320245325490562923159879680000 * 27683312883321079004567437312 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P00AtanValue.hi)) = N3.frac (1690167027401503673402006828354547) (17717320245325490562923159879680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (35434640490650981125846319759360000 : Nat) := by decide +kernel
  have hInt79 : (104889355373 : Int) * 35434640490650981125846319759360000 ≤ (3380334054753764867572492689080611 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (3380334054753764867572492689080611 : Int) * 1099511627776 < ((104889355373 : Int)+1) * 35434640490650981125846319759360000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P00AtanValue.lo))) = N3.frac (104889355373) 1099511627776 := root129_rdn_cert (104889355373 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17717320245325490562923159879680000 : Nat) := by decide +kernel
  have hInt83 : ((104889355376 : Int)-1) * 17717320245325490562923159879680000 < (1690167027401503673402006828354547 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1690167027401503673402006828354547 : Int) * 1099511627776 ≤ (104889355376 : Int) * 17717320245325490562923159879680000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P00AtanValue.hi))) = N3.frac (104889355376) 1099511627776 := root129_rup_cert (104889355376 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G028082P00.g.lo = N3.frac (104889355373) (1099511627776) := by simp only [q11EdgeS005G028082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (104889355373 : Int) * 1099511627776 = (104889355373 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P00AtanValue.lo))) = q11EdgeS005G028082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G028082P00.g.hi = N3.frac (6555584711) (68719476736) := by simp only [q11EdgeS005G028082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (104889355376 : Int) * 68719476736 = (6555584711 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P00AtanValue.hi))) = q11EdgeS005G028082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G028082P00.l.lo = N3.frac (-482175878451) (1099511627776) := by simp only [q11EdgeS005G028082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-482175878451 : Int) * 1099511627776 = (-482175878451 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P00LogValue.lo) = q11EdgeS005G028082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G028082P00.l.hi = N3.frac (-964351756899) (2199023255552) := by simp only [q11EdgeS005G028082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-964351756899 : Int) * 2199023255552 = (-964351756899 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P00LogValue.hi) = q11EdgeS005G028082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G028082P00.a.lo = N3.frac (-87506362379) (274877906944) := by simp only [q11EdgeS005G028082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-87506362379 : Int) * 274877906944 = (-87506362379 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G028082P00AtanValue.lo = q11EdgeS005G028082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G028082P00.a.hi = N3.frac (-175012724757) (549755813888) := by simp only [q11EdgeS005G028082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-175012724757 : Int) * 549755813888 = (-175012724757 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G028082P00AtanValue.hi = q11EdgeS005G028082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G028082P00_exact : edge (q11EdgeS005G028082X - pinnedEdge 0) q11EdgeS005G028082Y = q11EdgeS005G028082P00 := by
  rw [q11EdgeS005G028082P00U_exact]
  exact q11EdgeS005G028082P00AtU_exact

end Li2Lean.P0.Q11Data
end
