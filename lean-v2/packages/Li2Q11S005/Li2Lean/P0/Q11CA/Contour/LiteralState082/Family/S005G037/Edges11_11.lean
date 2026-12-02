/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G037.Coordinates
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

def q11EdgeS005G037082F02U : Rat := ((1960827293461396622149 : Rat) / 831065587905948005000)
def q11EdgeS005G037082F02LogArgument : Rat := ((3858411809898888471969110930744507077378201 : Rat) / 690670011401458990954349657763480025000000)
def q11EdgeS005G037082F02AtanArgument : Rat := ((1960827293461396622149 : Rat) / 116482338213750000000)
theorem q11EdgeS005G037082F02U_exact : q11EdgeS005G037082X + frequencyEdge 2 = q11EdgeS005G037082F02U := by
  have hBridge1 : q11EdgeS005G037082X = N3.frac (-116836676303473390351) (831065587905948005000) := by simp only [q11EdgeS005G037082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-116836676303473390351 : Int) * 2 + (5 : Int) * 831065587905948005000) * (831065587905948005000 : Int) = (1960827293461396622149 : Int) * 831065587905948005000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G037082X + frequencyEdge 2) = N3.frac (1960827293461396622149) (831065587905948005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G037082F02U = N3.frac (1960827293461396622149) (831065587905948005000) := by simp only [q11EdgeS005G037082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1960827293461396622149 : Int) * 831065587905948005000 = (1960827293461396622149 : Int) * 831065587905948005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G037082X + frequencyEdge 2) = q11EdgeS005G037082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G037082F02LogArgument_exact : q11EdgeS005G037082F02U ^ 2 + q11EdgeS005G037082Y ^ 2 = q11EdgeS005G037082F02LogArgument := by
  have hBridge1 : q11EdgeS005G037082F02U = N3.frac (1960827293461396622149) (831065587905948005000) := by simp only [q11EdgeS005G037082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1960827293461396622149 : Int) * (1960827293461396622149 : Int) * (690670011401458990954349657763480025000000 : Int) = (3844843674783146028428421868244507077378201 : Int) * 831065587905948005000 * 831065587905948005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F02U * q11EdgeS005G037082F02U) = N3.frac (3844843674783146028428421868244507077378201) (690670011401458990954349657763480025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F02U ^ 2) = (q11EdgeS005G037082F02U * q11EdgeS005G037082F02U) := pow_two q11EdgeS005G037082F02U
  have hBridge8 : (q11EdgeS005G037082F02U ^ 2) = N3.frac (3844843674783146028428421868244507077378201) (690670011401458990954349657763480025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082Y = N3.frac (23296467642750000) (166213117581189601) := by simp only [q11EdgeS005G037082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (23296467642750000 : Int) * (23296467642750000 : Int) * (27626800456058359638173986310539201 : Int) = (542725404629697741627562500000000 : Int) * 166213117581189601 * 166213117581189601 := by decide +kernel
  have hBridge14 : (q11EdgeS005G037082Y * q11EdgeS005G037082Y) = N3.frac (542725404629697741627562500000000) (27626800456058359638173986310539201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G037082Y ^ 2) = (q11EdgeS005G037082Y * q11EdgeS005G037082Y) := pow_two q11EdgeS005G037082Y
  have hBridge16 : (q11EdgeS005G037082Y ^ 2) = N3.frac (542725404629697741627562500000000) (27626800456058359638173986310539201) := hBridge15.trans hBridge14
  have hInt17 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((3844843674783146028428421868244507077378201 : Int) * 27626800456058359638173986310539201 + (542725404629697741627562500000000 : Int) * 690670011401458990954349657763480025000000) * (690670011401458990954349657763480025000000 : Int) = (3858411809898888471969110930744507077378201 : Int) * 690670011401458990954349657763480025000000 * 27626800456058359638173986310539201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G037082F02U ^ 2) + (q11EdgeS005G037082Y ^ 2)) = N3.frac (3858411809898888471969110930744507077378201) (690670011401458990954349657763480025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G037082F02LogArgument = N3.frac (3858411809898888471969110930744507077378201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3858411809898888471969110930744507077378201 : Int) * 690670011401458990954349657763480025000000 = (3858411809898888471969110930744507077378201 : Int) * 690670011401458990954349657763480025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G037082F02U ^ 2) + (q11EdgeS005G037082Y ^ 2)) = q11EdgeS005G037082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G037082F02AtanArgument_exact : q11EdgeS005G037082F02U / q11EdgeS005G037082Y = q11EdgeS005G037082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G037082F02U = N3.frac (1960827293461396622149) (831065587905948005000) := by simp only [q11EdgeS005G037082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082Y = N3.frac (23296467642750000) (166213117581189601) := by simp only [q11EdgeS005G037082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (23296467642750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1960827293461396622149 : Int) * 166213117581189601 * (116482338213750000000 : Int) = (1960827293461396622149 : Int) * 831065587905948005000 * (23296467642750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F02U / q11EdgeS005G037082Y) = N3.frac (1960827293461396622149) (116482338213750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G037082F02AtanArgument = N3.frac (1960827293461396622149) (116482338213750000000) := by simp only [q11EdgeS005G037082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1960827293461396622149 : Int) * 116482338213750000000 = (1960827293461396622149 : Int) * 116482338213750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G037082F02U / q11EdgeS005G037082Y) = q11EdgeS005G037082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G037082F02LogK : Int := 3
def q11EdgeS005G037082F02LogDown : Rat := ((767799488123 : Rat) / 1099511627776)
def q11EdgeS005G037082F02LogUp : Rat := ((191949872031 : Rat) / 274877906944)
def q11EdgeS005G037082F02LogY : Rat := ((-331712139653 : Rat) / 1867311115899)
theorem q11EdgeS005G037082F02LogK_exact : logRed q11EdgeS005G037082F02LogArgument = q11EdgeS005G037082F02LogK := by
  have hBridge1 : q11EdgeS005G037082F02LogArgument = N3.frac (3858411809898888471969110930744507077378201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (690670011401458990954349657763480025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (90565902662932517720951534187308614861801 : Int) * 3858411809898888471969110930744507077378201 + (-505944289805998446249574631787612360457401 : Int) * 690670011401458990954349657763480025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G037082F02LogArgument.num = (3858411809898888471969110930744507077378201 : Int) ∧ q11EdgeS005G037082F02LogArgument.den = (690670011401458990954349657763480025000000 : Nat) := N3.canonical hInt2 (90565902662932517720951534187308614861801) (-505944289805998446249574631787612360457401) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3858411809898888471969110930744507077378201 := by decide +kernel
  have hInt6 : (3858411809898888471969110930744507077378201 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 3858411809898888471969110930744507077378201 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 690670011401458990954349657763480025000000 := by decide +kernel
  have hInt9 : (690670011401458990954349657763480025000000 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 690670011401458990954349657763480025000000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (5525360091211671927634797262107840200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3858411809898888471969110930744507077378201 : Int) * 1 * (5525360091211671927634797262107840200000000 : Int) = (3858411809898888471969110930744507077378201 : Int) * 690670011401458990954349657763480025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082F02LogArgument / pow2z (3 : Int)) = N3.frac (3858411809898888471969110930744507077378201) (5525360091211671927634797262107840200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (5525360091211671927634797262107840200000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (3858411809898888471969110930744507077378201 : Int) * 3 ≤ (4 : Int) * 5525360091211671927634797262107840200000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G037082F02LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (5525360091211671927634797262107840200000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 5525360091211671927634797262107840200000000 ≤ (3858411809898888471969110930744507077378201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G037082F02LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 138 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G037082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G037082F02LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3858411809898888471969110930744507077378201 : Int) - (Nat.log2 690670011401458990954349657763480025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G037082F02LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS005G037082F02LogDown_exact : rdn (q11EdgeS005G037082F02LogArgument / pow2z q11EdgeS005G037082F02LogK) = q11EdgeS005G037082F02LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G037082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G037082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G037082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F02LogArgument = N3.frac (3858411809898888471969110930744507077378201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5525360091211671927634797262107840200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3858411809898888471969110930744507077378201 : Int) * 1 * (5525360091211671927634797262107840200000000 : Int) = (3858411809898888471969110930744507077378201 : Int) * 690670011401458990954349657763480025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F02LogArgument / pow2z q11EdgeS005G037082F02LogK) = N3.frac (3858411809898888471969110930744507077378201) (5525360091211671927634797262107840200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5525360091211671927634797262107840200000000 : Nat) := by decide +kernel
  have hInt17 : (767799488123 : Int) * 5525360091211671927634797262107840200000000 ≤ (3858411809898888471969110930744507077378201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3858411809898888471969110930744507077378201 : Int) * 1099511627776 < ((767799488123 : Int)+1) * 5525360091211671927634797262107840200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G037082F02LogArgument / pow2z q11EdgeS005G037082F02LogK)) = N3.frac (767799488123) 1099511627776 := root129_rdn_cert (767799488123 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G037082F02LogDown = N3.frac (767799488123) (1099511627776) := by simp only [q11EdgeS005G037082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (767799488123 : Int) * 1099511627776 = (767799488123 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G037082F02LogArgument / pow2z q11EdgeS005G037082F02LogK)) = q11EdgeS005G037082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G037082F02LogUp_exact : rup (q11EdgeS005G037082F02LogArgument / pow2z q11EdgeS005G037082F02LogK) = q11EdgeS005G037082F02LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G037082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G037082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G037082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F02LogArgument = N3.frac (3858411809898888471969110930744507077378201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5525360091211671927634797262107840200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3858411809898888471969110930744507077378201 : Int) * 1 * (5525360091211671927634797262107840200000000 : Int) = (3858411809898888471969110930744507077378201 : Int) * 690670011401458990954349657763480025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F02LogArgument / pow2z q11EdgeS005G037082F02LogK) = N3.frac (3858411809898888471969110930744507077378201) (5525360091211671927634797262107840200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5525360091211671927634797262107840200000000 : Nat) := by decide +kernel
  have hInt17 : ((767799488124 : Int)-1) * 5525360091211671927634797262107840200000000 < (3858411809898888471969110930744507077378201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3858411809898888471969110930744507077378201 : Int) * 1099511627776 ≤ (767799488124 : Int) * 5525360091211671927634797262107840200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G037082F02LogArgument / pow2z q11EdgeS005G037082F02LogK)) = N3.frac (767799488124) 1099511627776 := root129_rup_cert (767799488124 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G037082F02LogUp = N3.frac (191949872031) (274877906944) := by simp only [q11EdgeS005G037082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (767799488124 : Int) * 274877906944 = (191949872031 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G037082F02LogArgument / pow2z q11EdgeS005G037082F02LogK)) = q11EdgeS005G037082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G037082F02LogY_exact : logCoordinate q11EdgeS005G037082F02LogDown = q11EdgeS005G037082F02LogY := by
  have hBridge1 : q11EdgeS005G037082F02LogDown = N3.frac (767799488123) (1099511627776) := by simp only [q11EdgeS005G037082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((767799488123 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-331712139653 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G037082F02LogDown - (1 : Rat)) = N3.frac (-331712139653) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((767799488123 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1867311115899 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G037082F02LogDown + (1 : Rat)) = N3.frac (1867311115899) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1867311115899 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1867311115899 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-331712139653 : Int) * 1099511627776 * (1867311115899 : Int) = (-331712139653 : Int) * 1099511627776 * (1867311115899 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G037082F02LogDown - (1 : Rat)) / (q11EdgeS005G037082F02LogDown + (1 : Rat))) = N3.frac (-331712139653) (1867311115899) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G037082F02LogDown = ((q11EdgeS005G037082F02LogDown - (1 : Rat)) / (q11EdgeS005G037082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G037082F02LogDown = N3.frac (-331712139653) (1867311115899) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G037082F02LogY = N3.frac (-331712139653) (1867311115899) := by simp only [q11EdgeS005G037082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1867311115899 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1867311115899 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-331712139653 : Int) * 1867311115899 = (-331712139653 : Int) * 1867311115899 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G037082F02LogDown = q11EdgeS005G037082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G037082F02LogH0 : Rat := ((22285225194962375272475421973529632204257248548404719220655404626771040777364879443562407692060631044182409839108898405924428 : Rat) / 22048804428270091186054211140573094188848423428096965363076843847412229170827687857737148630890453080895655971328608426337265)
def q11EdgeS005G037082F02LogH1 : Rat := ((2148636208137908231267869240832229210558257869005069749806343552830869333802174392887194213700642707 : Rat) / 6323414929528654488247857990140188473350297416146695439894040091949408694907193998837355207468314265)
def q11EdgeS005G037082F02LogH2 : Rat := ((371081880525922004020146359713524645161382789547777201210767072120181138528 : Rat) / 1813503153926930336418013188786746090557200126243761334632370522458888891265)
def q11EdgeS005G037082F02LogH3 : Rat := ((15234073481709664294947720100760260895745790834895 : Rat) / 104019544058231500914705693169835988100824033613653)
def q11EdgeS005G037082F02LogH4 : Rat := ((485748831253064161617332 : Rat) / 4261706537684406079595579)
def q11EdgeS005G037082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G037082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G037082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G037082F02LogP1 : Rat := ((110032943593171374960409 : Rat) / 3486850803559968610578201)
def q11EdgeS005G037082F02LogP2 : Rat := ((12107248675778033532352901579796129186317447281 : Rat) / 12158128526286798808212353747123686920875536396401)
def q11EdgeS005G037082F02LogP3 : Rat := ((1332196210610383188316322738273466924126662499255620822545287319697929 : Rat) / 42393580221668501370810697919690168350687795158945070160237232992545454601)
def q11EdgeS005G037082F02LogP4 : Rat := ((146585470497128946532975810746249717271620347431079508248033099346734794084941659308214292961 : Rat) / 147820089261708806218781095873407003273123835702130542750769768383232930530298041531262849005752801)
def q11EdgeS005G037082F02LogP5 : Rat := ((16129230806789076121513420409035794984219992770637685366694284349198372607631523888456296343181109939657679302381049 : Rat) / 515426597024495638115552987701708695323729378838630359136861284744701461136231664206842435527309292800158191537551885291001)
def q11EdgeS005G037082F02LogP6 : Rat := ((1774746743564664440618010502708668666712351471585728762634368010218247879530466248783663761872583775691424494601203066378627428011806889041 : Rat) / 1797215644011042741824070474209541717120351895345627384805850064695217865422739684491750699587196731616896213483453946582831684038288313105752069201)
theorem q11EdgeS005G037082F02LogH6_exact : hsum (q11EdgeS005G037082F02LogY ^ 2) 6 0 = q11EdgeS005G037082F02LogH6 := by
  have hBridge1 : q11EdgeS005G037082F02LogY = N3.frac (-331712139653) (1867311115899) := by simp only [q11EdgeS005G037082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1867311115899 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1867311115899 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3486850803559968610578201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-331712139653 : Int) * (-331712139653 : Int) * (3486850803559968610578201 : Int) = (110032943593171374960409 : Int) * 1867311115899 * 1867311115899 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogY) = N3.frac (110032943593171374960409) (3486850803559968610578201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F02LogY ^ 2) = (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogY) := pow_two q11EdgeS005G037082F02LogY
  have hBridge8 : (q11EdgeS005G037082F02LogY ^ 2) = N3.frac (110032943593171374960409) (3486850803559968610578201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G037082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G037082F02LogH5_exact : hsum (q11EdgeS005G037082F02LogY ^ 2) 5 1 = q11EdgeS005G037082F02LogH5 := by
  have hBridge1 : q11EdgeS005G037082F02LogY = N3.frac (-331712139653) (1867311115899) := by simp only [q11EdgeS005G037082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1867311115899 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1867311115899 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3486850803559968610578201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-331712139653 : Int) * (-331712139653 : Int) * (3486850803559968610578201 : Int) = (110032943593171374960409 : Int) * 1867311115899 * 1867311115899 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogY) = N3.frac (110032943593171374960409) (3486850803559968610578201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F02LogY ^ 2) = (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogY) := pow_two q11EdgeS005G037082F02LogY
  have hBridge8 : (q11EdgeS005G037082F02LogY ^ 2) = N3.frac (110032943593171374960409) (3486850803559968610578201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3486850803559968610578201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (110032943593171374960409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3486850803559968610578201 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082F02LogY ^ 2) * q11EdgeS005G037082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G037082F02LogY ^ 2) * q11EdgeS005G037082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G037082F02LogY ^ 2) * q11EdgeS005G037082F02LogH6)) = q11EdgeS005G037082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082F02LogY ^ 2) 5 0 q11EdgeS005G037082F02LogH6 q11EdgeS005G037082F02LogH5 q11EdgeS005G037082F02LogH6_exact hBridge32
theorem q11EdgeS005G037082F02LogH4_exact : hsum (q11EdgeS005G037082F02LogY ^ 2) 4 2 = q11EdgeS005G037082F02LogH4 := by
  have hBridge1 : q11EdgeS005G037082F02LogY = N3.frac (-331712139653) (1867311115899) := by simp only [q11EdgeS005G037082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1867311115899 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1867311115899 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3486850803559968610578201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-331712139653 : Int) * (-331712139653 : Int) * (3486850803559968610578201 : Int) = (110032943593171374960409 : Int) * 1867311115899 * 1867311115899 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogY) = N3.frac (110032943593171374960409) (3486850803559968610578201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F02LogY ^ 2) = (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogY) := pow_two q11EdgeS005G037082F02LogY
  have hBridge8 : (q11EdgeS005G037082F02LogY ^ 2) = N3.frac (110032943593171374960409) (3486850803559968610578201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F02LogH4 = N3.frac (485748831253064161617332) (4261706537684406079595579) := by simp only [q11EdgeS005G037082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3486850803559968610578201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (38355358839159654716360211 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (110032943593171374960409 : Int) * (1 : Int) * (38355358839159654716360211 : Int) = (110032943593171374960409 : Int) * 3486850803559968610578201 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082F02LogY ^ 2) * q11EdgeS005G037082F02LogH5) = N3.frac (110032943593171374960409) (38355358839159654716360211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (38355358839159654716360211 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4261706537684406079595579 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 38355358839159654716360211 + (110032943593171374960409 : Int) * 9) * (4261706537684406079595579 : Int) = (485748831253064161617332 : Int) * 9 * 38355358839159654716360211 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G037082F02LogY ^ 2) * q11EdgeS005G037082F02LogH5)) = N3.frac (485748831253064161617332) (4261706537684406079595579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4261706537684406079595579 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4261706537684406079595579 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (485748831253064161617332 : Int) * 4261706537684406079595579 = (485748831253064161617332 : Int) * 4261706537684406079595579 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G037082F02LogY ^ 2) * q11EdgeS005G037082F02LogH5)) = q11EdgeS005G037082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082F02LogY ^ 2) 4 1 q11EdgeS005G037082F02LogH5 q11EdgeS005G037082F02LogH4 q11EdgeS005G037082F02LogH5_exact hBridge32
theorem q11EdgeS005G037082F02LogH3_exact : hsum (q11EdgeS005G037082F02LogY ^ 2) 3 3 = q11EdgeS005G037082F02LogH3 := by
  have hBridge1 : q11EdgeS005G037082F02LogY = N3.frac (-331712139653) (1867311115899) := by simp only [q11EdgeS005G037082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1867311115899 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1867311115899 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3486850803559968610578201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-331712139653 : Int) * (-331712139653 : Int) * (3486850803559968610578201 : Int) = (110032943593171374960409 : Int) * 1867311115899 * 1867311115899 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogY) = N3.frac (110032943593171374960409) (3486850803559968610578201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F02LogY ^ 2) = (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogY) := pow_two q11EdgeS005G037082F02LogY
  have hBridge8 : (q11EdgeS005G037082F02LogY ^ 2) = N3.frac (110032943593171374960409) (3486850803559968610578201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F02LogH3 = N3.frac (15234073481709664294947720100760260895745790834895) (104019544058231500914705693169835988100824033613653) := by simp only [q11EdgeS005G037082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082F02LogH4 = N3.frac (485748831253064161617332) (4261706537684406079595579) := by simp only [q11EdgeS005G037082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3486850803559968610578201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4261706537684406079595579 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14859934865461642987815099024262284014403433373379 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (110032943593171374960409 : Int) * (485748831253064161617332 : Int) * (14859934865461642987815099024262284014403433373379 : Int) = (53448373749717329590374439499710983048908208788 : Int) * 3486850803559968610578201 * 4261706537684406079595579 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082F02LogY ^ 2) * q11EdgeS005G037082F02LogH4) = N3.frac (53448373749717329590374439499710983048908208788) (14859934865461642987815099024262284014403433373379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14859934865461642987815099024262284014403433373379 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (104019544058231500914705693169835988100824033613653 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14859934865461642987815099024262284014403433373379 + (53448373749717329590374439499710983048908208788 : Int) * 7) * (104019544058231500914705693169835988100824033613653 : Int) = (15234073481709664294947720100760260895745790834895 : Int) * 7 * 14859934865461642987815099024262284014403433373379 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G037082F02LogY ^ 2) * q11EdgeS005G037082F02LogH4)) = N3.frac (15234073481709664294947720100760260895745790834895) (104019544058231500914705693169835988100824033613653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (104019544058231500914705693169835988100824033613653 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (104019544058231500914705693169835988100824033613653 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15234073481709664294947720100760260895745790834895 : Int) * 104019544058231500914705693169835988100824033613653 = (15234073481709664294947720100760260895745790834895 : Int) * 104019544058231500914705693169835988100824033613653 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G037082F02LogY ^ 2) * q11EdgeS005G037082F02LogH4)) = q11EdgeS005G037082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082F02LogY ^ 2) 3 2 q11EdgeS005G037082F02LogH4 q11EdgeS005G037082F02LogH3 q11EdgeS005G037082F02LogH4_exact hBridge32
theorem q11EdgeS005G037082F02LogH2_exact : hsum (q11EdgeS005G037082F02LogY ^ 2) 2 4 = q11EdgeS005G037082F02LogH2 := by
  have hBridge1 : q11EdgeS005G037082F02LogY = N3.frac (-331712139653) (1867311115899) := by simp only [q11EdgeS005G037082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1867311115899 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1867311115899 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3486850803559968610578201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-331712139653 : Int) * (-331712139653 : Int) * (3486850803559968610578201 : Int) = (110032943593171374960409 : Int) * 1867311115899 * 1867311115899 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogY) = N3.frac (110032943593171374960409) (3486850803559968610578201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F02LogY ^ 2) = (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogY) := pow_two q11EdgeS005G037082F02LogY
  have hBridge8 : (q11EdgeS005G037082F02LogY ^ 2) = N3.frac (110032943593171374960409) (3486850803559968610578201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F02LogH2 = N3.frac (371081880525922004020146359713524645161382789547777201210767072120181138528) (1813503153926930336418013188786746090557200126243761334632370522458888891265) := by simp only [q11EdgeS005G037082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082F02LogH3 = N3.frac (15234073481709664294947720100760260895745790834895) (104019544058231500914705693169835988100824033613653) := by simp only [q11EdgeS005G037082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3486850803559968610578201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (104019544058231500914705693169835988100824033613653 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (362700630785386067283602637757349218111440025248752266926474104491777778253 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (110032943593171374960409 : Int) * (15234073481709664294947720100760260895745790834895 : Int) * (362700630785386067283602637757349218111440025248752266926474104491777778253 : Int) = (1676249948107187347308744391235085409988552859804986856858593525680672055 : Int) * 3486850803559968610578201 * 104019544058231500914705693169835988100824033613653 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082F02LogY ^ 2) * q11EdgeS005G037082F02LogH3) = N3.frac (1676249948107187347308744391235085409988552859804986856858593525680672055) (362700630785386067283602637757349218111440025248752266926474104491777778253) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (362700630785386067283602637757349218111440025248752266926474104491777778253 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1813503153926930336418013188786746090557200126243761334632370522458888891265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 362700630785386067283602637757349218111440025248752266926474104491777778253 + (1676249948107187347308744391235085409988552859804986856858593525680672055 : Int) * 5) * (1813503153926930336418013188786746090557200126243761334632370522458888891265 : Int) = (371081880525922004020146359713524645161382789547777201210767072120181138528 : Int) * 5 * 362700630785386067283602637757349218111440025248752266926474104491777778253 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G037082F02LogY ^ 2) * q11EdgeS005G037082F02LogH3)) = N3.frac (371081880525922004020146359713524645161382789547777201210767072120181138528) (1813503153926930336418013188786746090557200126243761334632370522458888891265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1813503153926930336418013188786746090557200126243761334632370522458888891265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1813503153926930336418013188786746090557200126243761334632370522458888891265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (371081880525922004020146359713524645161382789547777201210767072120181138528 : Int) * 1813503153926930336418013188786746090557200126243761334632370522458888891265 = (371081880525922004020146359713524645161382789547777201210767072120181138528 : Int) * 1813503153926930336418013188786746090557200126243761334632370522458888891265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G037082F02LogY ^ 2) * q11EdgeS005G037082F02LogH3)) = q11EdgeS005G037082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082F02LogY ^ 2) 2 3 q11EdgeS005G037082F02LogH3 q11EdgeS005G037082F02LogH2 q11EdgeS005G037082F02LogH3_exact hBridge32
theorem q11EdgeS005G037082F02LogH1_exact : hsum (q11EdgeS005G037082F02LogY ^ 2) 1 5 = q11EdgeS005G037082F02LogH1 := by
  have hBridge1 : q11EdgeS005G037082F02LogY = N3.frac (-331712139653) (1867311115899) := by simp only [q11EdgeS005G037082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1867311115899 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1867311115899 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3486850803559968610578201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-331712139653 : Int) * (-331712139653 : Int) * (3486850803559968610578201 : Int) = (110032943593171374960409 : Int) * 1867311115899 * 1867311115899 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogY) = N3.frac (110032943593171374960409) (3486850803559968610578201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F02LogY ^ 2) = (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogY) := pow_two q11EdgeS005G037082F02LogY
  have hBridge8 : (q11EdgeS005G037082F02LogY ^ 2) = N3.frac (110032943593171374960409) (3486850803559968610578201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F02LogH1 = N3.frac (2148636208137908231267869240832229210558257869005069749806343552830869333802174392887194213700642707) (6323414929528654488247857990140188473350297416146695439894040091949408694907193998837355207468314265) := by simp only [q11EdgeS005G037082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082F02LogH2 = N3.frac (371081880525922004020146359713524645161382789547777201210767072120181138528) (1813503153926930336418013188786746090557200126243761334632370522458888891265) := by simp only [q11EdgeS005G037082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3486850803559968610578201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1813503153926930336418013188786746090557200126243761334632370522458888891265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6323414929528654488247857990140188473350297416146695439894040091949408694907193998837355207468314265 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (110032943593171374960409 : Int) * (371081880525922004020146359713524645161382789547777201210767072120181138528 : Int) * (6323414929528654488247857990140188473350297416146695439894040091949408694907193998837355207468314265 : Int) = (40831231628356735185249910785499719441492063622837936508330188847733102166443059941409144544537952 : Int) * 3486850803559968610578201 * 1813503153926930336418013188786746090557200126243761334632370522458888891265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082F02LogY ^ 2) * q11EdgeS005G037082F02LogH2) = N3.frac (40831231628356735185249910785499719441492063622837936508330188847733102166443059941409144544537952) (6323414929528654488247857990140188473350297416146695439894040091949408694907193998837355207468314265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6323414929528654488247857990140188473350297416146695439894040091949408694907193998837355207468314265 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6323414929528654488247857990140188473350297416146695439894040091949408694907193998837355207468314265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6323414929528654488247857990140188473350297416146695439894040091949408694907193998837355207468314265 + (40831231628356735185249910785499719441492063622837936508330188847733102166443059941409144544537952 : Int) * 3) * (6323414929528654488247857990140188473350297416146695439894040091949408694907193998837355207468314265 : Int) = (2148636208137908231267869240832229210558257869005069749806343552830869333802174392887194213700642707 : Int) * 3 * 6323414929528654488247857990140188473350297416146695439894040091949408694907193998837355207468314265 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G037082F02LogY ^ 2) * q11EdgeS005G037082F02LogH2)) = N3.frac (2148636208137908231267869240832229210558257869005069749806343552830869333802174392887194213700642707) (6323414929528654488247857990140188473350297416146695439894040091949408694907193998837355207468314265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6323414929528654488247857990140188473350297416146695439894040091949408694907193998837355207468314265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6323414929528654488247857990140188473350297416146695439894040091949408694907193998837355207468314265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2148636208137908231267869240832229210558257869005069749806343552830869333802174392887194213700642707 : Int) * 6323414929528654488247857990140188473350297416146695439894040091949408694907193998837355207468314265 = (2148636208137908231267869240832229210558257869005069749806343552830869333802174392887194213700642707 : Int) * 6323414929528654488247857990140188473350297416146695439894040091949408694907193998837355207468314265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G037082F02LogY ^ 2) * q11EdgeS005G037082F02LogH2)) = q11EdgeS005G037082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082F02LogY ^ 2) 1 4 q11EdgeS005G037082F02LogH2 q11EdgeS005G037082F02LogH1 q11EdgeS005G037082F02LogH2_exact hBridge32
theorem q11EdgeS005G037082F02LogH0_exact : hsum (q11EdgeS005G037082F02LogY ^ 2) 0 6 = q11EdgeS005G037082F02LogH0 := by
  have hBridge1 : q11EdgeS005G037082F02LogY = N3.frac (-331712139653) (1867311115899) := by simp only [q11EdgeS005G037082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1867311115899 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1867311115899 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3486850803559968610578201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-331712139653 : Int) * (-331712139653 : Int) * (3486850803559968610578201 : Int) = (110032943593171374960409 : Int) * 1867311115899 * 1867311115899 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogY) = N3.frac (110032943593171374960409) (3486850803559968610578201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F02LogY ^ 2) = (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogY) := pow_two q11EdgeS005G037082F02LogY
  have hBridge8 : (q11EdgeS005G037082F02LogY ^ 2) = N3.frac (110032943593171374960409) (3486850803559968610578201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F02LogH0 = N3.frac (22285225194962375272475421973529632204257248548404719220655404626771040777364879443562407692060631044182409839108898405924428) (22048804428270091186054211140573094188848423428096965363076843847412229170827687857737148630890453080895655971328608426337265) := by simp only [q11EdgeS005G037082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082F02LogH1 = N3.frac (2148636208137908231267869240832229210558257869005069749806343552830869333802174392887194213700642707) (6323414929528654488247857990140188473350297416146695439894040091949408694907193998837355207468314265) := by simp only [q11EdgeS005G037082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3486850803559968610578201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6323414929528654488247857990140188473350297416146695439894040091949408694907193998837355207468314265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (22048804428270091186054211140573094188848423428096965363076843847412229170827687857737148630890453080895655971328608426337265 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (110032943593171374960409 : Int) * (2148636208137908231267869240832229210558257869005069749806343552830869333802174392887194213700642707 : Int) * (22048804428270091186054211140573094188848423428096965363076843847412229170827687857737148630890453080895655971328608426337265 : Int) = (236420766692284086421210832956538015408825120307753857578560779358811606537191585825259061170177963286753867780289979587163 : Int) * 3486850803559968610578201 * 6323414929528654488247857990140188473350297416146695439894040091949408694907193998837355207468314265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082F02LogY ^ 2) * q11EdgeS005G037082F02LogH1) = N3.frac (236420766692284086421210832956538015408825120307753857578560779358811606537191585825259061170177963286753867780289979587163) (22048804428270091186054211140573094188848423428096965363076843847412229170827687857737148630890453080895655971328608426337265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (22048804428270091186054211140573094188848423428096965363076843847412229170827687857737148630890453080895655971328608426337265 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (22048804428270091186054211140573094188848423428096965363076843847412229170827687857737148630890453080895655971328608426337265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 22048804428270091186054211140573094188848423428096965363076843847412229170827687857737148630890453080895655971328608426337265 + (236420766692284086421210832956538015408825120307753857578560779358811606537191585825259061170177963286753867780289979587163 : Int) * 1) * (22048804428270091186054211140573094188848423428096965363076843847412229170827687857737148630890453080895655971328608426337265 : Int) = (22285225194962375272475421973529632204257248548404719220655404626771040777364879443562407692060631044182409839108898405924428 : Int) * 1 * 22048804428270091186054211140573094188848423428096965363076843847412229170827687857737148630890453080895655971328608426337265 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G037082F02LogY ^ 2) * q11EdgeS005G037082F02LogH1)) = N3.frac (22285225194962375272475421973529632204257248548404719220655404626771040777364879443562407692060631044182409839108898405924428) (22048804428270091186054211140573094188848423428096965363076843847412229170827687857737148630890453080895655971328608426337265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22048804428270091186054211140573094188848423428096965363076843847412229170827687857737148630890453080895655971328608426337265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22048804428270091186054211140573094188848423428096965363076843847412229170827687857737148630890453080895655971328608426337265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (22285225194962375272475421973529632204257248548404719220655404626771040777364879443562407692060631044182409839108898405924428 : Int) * 22048804428270091186054211140573094188848423428096965363076843847412229170827687857737148630890453080895655971328608426337265 = (22285225194962375272475421973529632204257248548404719220655404626771040777364879443562407692060631044182409839108898405924428 : Int) * 22048804428270091186054211140573094188848423428096965363076843847412229170827687857737148630890453080895655971328608426337265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G037082F02LogY ^ 2) * q11EdgeS005G037082F02LogH1)) = q11EdgeS005G037082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082F02LogY ^ 2) 0 5 q11EdgeS005G037082F02LogH1 q11EdgeS005G037082F02LogH0 q11EdgeS005G037082F02LogH1_exact hBridge32
theorem q11EdgeS005G037082F02LogP0_exact : (q11EdgeS005G037082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G037082F02LogP0 := by
  have hBridge1 : q11EdgeS005G037082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G037082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G037082F02LogP1_exact : (q11EdgeS005G037082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G037082F02LogP1 := by
  have hBridge1 : q11EdgeS005G037082F02LogP1 = N3.frac (110032943593171374960409) (3486850803559968610578201) := by simp only [q11EdgeS005G037082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F02LogY = N3.frac (-331712139653) (1867311115899) := by simp only [q11EdgeS005G037082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1867311115899 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1867311115899 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3486850803559968610578201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-331712139653 : Int) * (-331712139653 : Int) * (3486850803559968610578201 : Int) = (110032943593171374960409 : Int) * 1867311115899 * 1867311115899 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogY) = N3.frac (110032943593171374960409) (3486850803559968610578201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F02LogY ^ 2) = (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogY) := pow_two q11EdgeS005G037082F02LogY
  have hBridge10 : (q11EdgeS005G037082F02LogY ^ 2) = N3.frac (110032943593171374960409) (3486850803559968610578201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3486850803559968610578201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3486850803559968610578201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (110032943593171374960409 : Int) * (3486850803559968610578201 : Int) = (110032943593171374960409 : Int) * 1 * 3486850803559968610578201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F02LogP0 * (q11EdgeS005G037082F02LogY ^ 2)) = N3.frac (110032943593171374960409) (3486850803559968610578201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3486850803559968610578201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3486850803559968610578201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (110032943593171374960409 : Int) * 3486850803559968610578201 = (110032943593171374960409 : Int) * 3486850803559968610578201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082F02LogP0 * (q11EdgeS005G037082F02LogY ^ 2)) = q11EdgeS005G037082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F02LogY ^ 2) 0 q11EdgeS005G037082F02LogP0 q11EdgeS005G037082F02LogP1 q11EdgeS005G037082F02LogP0_exact hBridge19
theorem q11EdgeS005G037082F02LogP2_exact : (q11EdgeS005G037082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G037082F02LogP2 := by
  have hBridge1 : q11EdgeS005G037082F02LogP2 = N3.frac (12107248675778033532352901579796129186317447281) (12158128526286798808212353747123686920875536396401) := by simp only [q11EdgeS005G037082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082F02LogP1 = N3.frac (110032943593171374960409) (3486850803559968610578201) := by simp only [q11EdgeS005G037082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F02LogY = N3.frac (-331712139653) (1867311115899) := by simp only [q11EdgeS005G037082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1867311115899 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1867311115899 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3486850803559968610578201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-331712139653 : Int) * (-331712139653 : Int) * (3486850803559968610578201 : Int) = (110032943593171374960409 : Int) * 1867311115899 * 1867311115899 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogY) = N3.frac (110032943593171374960409) (3486850803559968610578201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F02LogY ^ 2) = (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogY) := pow_two q11EdgeS005G037082F02LogY
  have hBridge10 : (q11EdgeS005G037082F02LogY ^ 2) = N3.frac (110032943593171374960409) (3486850803559968610578201) := hBridge9.trans hBridge8
  have hInt11 : (3486850803559968610578201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3486850803559968610578201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12158128526286798808212353747123686920875536396401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (110032943593171374960409 : Int) * (110032943593171374960409 : Int) * (12158128526286798808212353747123686920875536396401 : Int) = (12107248675778033532352901579796129186317447281 : Int) * 3486850803559968610578201 * 3486850803559968610578201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F02LogP1 * (q11EdgeS005G037082F02LogY ^ 2)) = N3.frac (12107248675778033532352901579796129186317447281) (12158128526286798808212353747123686920875536396401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12158128526286798808212353747123686920875536396401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (12158128526286798808212353747123686920875536396401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12107248675778033532352901579796129186317447281 : Int) * 12158128526286798808212353747123686920875536396401 = (12107248675778033532352901579796129186317447281 : Int) * 12158128526286798808212353747123686920875536396401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082F02LogP1 * (q11EdgeS005G037082F02LogY ^ 2)) = q11EdgeS005G037082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F02LogY ^ 2) 1 q11EdgeS005G037082F02LogP1 q11EdgeS005G037082F02LogP2 q11EdgeS005G037082F02LogP1_exact hBridge19
theorem q11EdgeS005G037082F02LogP3_exact : (q11EdgeS005G037082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G037082F02LogP3 := by
  have hBridge1 : q11EdgeS005G037082F02LogP3 = N3.frac (1332196210610383188316322738273466924126662499255620822545287319697929) (42393580221668501370810697919690168350687795158945070160237232992545454601) := by simp only [q11EdgeS005G037082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082F02LogP2 = N3.frac (12107248675778033532352901579796129186317447281) (12158128526286798808212353747123686920875536396401) := by simp only [q11EdgeS005G037082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F02LogY = N3.frac (-331712139653) (1867311115899) := by simp only [q11EdgeS005G037082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1867311115899 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1867311115899 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3486850803559968610578201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-331712139653 : Int) * (-331712139653 : Int) * (3486850803559968610578201 : Int) = (110032943593171374960409 : Int) * 1867311115899 * 1867311115899 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogY) = N3.frac (110032943593171374960409) (3486850803559968610578201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F02LogY ^ 2) = (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogY) := pow_two q11EdgeS005G037082F02LogY
  have hBridge10 : (q11EdgeS005G037082F02LogY ^ 2) = N3.frac (110032943593171374960409) (3486850803559968610578201) := hBridge9.trans hBridge8
  have hInt11 : (12158128526286798808212353747123686920875536396401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3486850803559968610578201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (42393580221668501370810697919690168350687795158945070160237232992545454601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12107248675778033532352901579796129186317447281 : Int) * (110032943593171374960409 : Int) * (42393580221668501370810697919690168350687795158945070160237232992545454601 : Int) = (1332196210610383188316322738273466924126662499255620822545287319697929 : Int) * 12158128526286798808212353747123686920875536396401 * 3486850803559968610578201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F02LogP2 * (q11EdgeS005G037082F02LogY ^ 2)) = N3.frac (1332196210610383188316322738273466924126662499255620822545287319697929) (42393580221668501370810697919690168350687795158945070160237232992545454601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42393580221668501370810697919690168350687795158945070160237232992545454601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (42393580221668501370810697919690168350687795158945070160237232992545454601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1332196210610383188316322738273466924126662499255620822545287319697929 : Int) * 42393580221668501370810697919690168350687795158945070160237232992545454601 = (1332196210610383188316322738273466924126662499255620822545287319697929 : Int) * 42393580221668501370810697919690168350687795158945070160237232992545454601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082F02LogP2 * (q11EdgeS005G037082F02LogY ^ 2)) = q11EdgeS005G037082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F02LogY ^ 2) 2 q11EdgeS005G037082F02LogP2 q11EdgeS005G037082F02LogP3 q11EdgeS005G037082F02LogP2_exact hBridge19
theorem q11EdgeS005G037082F02LogP4_exact : (q11EdgeS005G037082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G037082F02LogP4 := by
  have hBridge1 : q11EdgeS005G037082F02LogP4 = N3.frac (146585470497128946532975810746249717271620347431079508248033099346734794084941659308214292961) (147820089261708806218781095873407003273123835702130542750769768383232930530298041531262849005752801) := by simp only [q11EdgeS005G037082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082F02LogP3 = N3.frac (1332196210610383188316322738273466924126662499255620822545287319697929) (42393580221668501370810697919690168350687795158945070160237232992545454601) := by simp only [q11EdgeS005G037082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F02LogY = N3.frac (-331712139653) (1867311115899) := by simp only [q11EdgeS005G037082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1867311115899 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1867311115899 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3486850803559968610578201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-331712139653 : Int) * (-331712139653 : Int) * (3486850803559968610578201 : Int) = (110032943593171374960409 : Int) * 1867311115899 * 1867311115899 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogY) = N3.frac (110032943593171374960409) (3486850803559968610578201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F02LogY ^ 2) = (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogY) := pow_two q11EdgeS005G037082F02LogY
  have hBridge10 : (q11EdgeS005G037082F02LogY ^ 2) = N3.frac (110032943593171374960409) (3486850803559968610578201) := hBridge9.trans hBridge8
  have hInt11 : (42393580221668501370810697919690168350687795158945070160237232992545454601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3486850803559968610578201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (147820089261708806218781095873407003273123835702130542750769768383232930530298041531262849005752801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1332196210610383188316322738273466924126662499255620822545287319697929 : Int) * (110032943593171374960409 : Int) * (147820089261708806218781095873407003273123835702130542750769768383232930530298041531262849005752801 : Int) = (146585470497128946532975810746249717271620347431079508248033099346734794084941659308214292961 : Int) * 42393580221668501370810697919690168350687795158945070160237232992545454601 * 3486850803559968610578201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F02LogP3 * (q11EdgeS005G037082F02LogY ^ 2)) = N3.frac (146585470497128946532975810746249717271620347431079508248033099346734794084941659308214292961) (147820089261708806218781095873407003273123835702130542750769768383232930530298041531262849005752801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (147820089261708806218781095873407003273123835702130542750769768383232930530298041531262849005752801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (147820089261708806218781095873407003273123835702130542750769768383232930530298041531262849005752801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (146585470497128946532975810746249717271620347431079508248033099346734794084941659308214292961 : Int) * 147820089261708806218781095873407003273123835702130542750769768383232930530298041531262849005752801 = (146585470497128946532975810746249717271620347431079508248033099346734794084941659308214292961 : Int) * 147820089261708806218781095873407003273123835702130542750769768383232930530298041531262849005752801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082F02LogP3 * (q11EdgeS005G037082F02LogY ^ 2)) = q11EdgeS005G037082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F02LogY ^ 2) 3 q11EdgeS005G037082F02LogP3 q11EdgeS005G037082F02LogP4 q11EdgeS005G037082F02LogP3_exact hBridge19
theorem q11EdgeS005G037082F02LogP5_exact : (q11EdgeS005G037082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G037082F02LogP5 := by
  have hBridge1 : q11EdgeS005G037082F02LogP5 = N3.frac (16129230806789076121513420409035794984219992770637685366694284349198372607631523888456296343181109939657679302381049) (515426597024495638115552987701708695323729378838630359136861284744701461136231664206842435527309292800158191537551885291001) := by simp only [q11EdgeS005G037082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082F02LogP4 = N3.frac (146585470497128946532975810746249717271620347431079508248033099346734794084941659308214292961) (147820089261708806218781095873407003273123835702130542750769768383232930530298041531262849005752801) := by simp only [q11EdgeS005G037082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F02LogY = N3.frac (-331712139653) (1867311115899) := by simp only [q11EdgeS005G037082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1867311115899 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1867311115899 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3486850803559968610578201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-331712139653 : Int) * (-331712139653 : Int) * (3486850803559968610578201 : Int) = (110032943593171374960409 : Int) * 1867311115899 * 1867311115899 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogY) = N3.frac (110032943593171374960409) (3486850803559968610578201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F02LogY ^ 2) = (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogY) := pow_two q11EdgeS005G037082F02LogY
  have hBridge10 : (q11EdgeS005G037082F02LogY ^ 2) = N3.frac (110032943593171374960409) (3486850803559968610578201) := hBridge9.trans hBridge8
  have hInt11 : (147820089261708806218781095873407003273123835702130542750769768383232930530298041531262849005752801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3486850803559968610578201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (515426597024495638115552987701708695323729378838630359136861284744701461136231664206842435527309292800158191537551885291001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (146585470497128946532975810746249717271620347431079508248033099346734794084941659308214292961 : Int) * (110032943593171374960409 : Int) * (515426597024495638115552987701708695323729378838630359136861284744701461136231664206842435527309292800158191537551885291001 : Int) = (16129230806789076121513420409035794984219992770637685366694284349198372607631523888456296343181109939657679302381049 : Int) * 147820089261708806218781095873407003273123835702130542750769768383232930530298041531262849005752801 * 3486850803559968610578201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F02LogP4 * (q11EdgeS005G037082F02LogY ^ 2)) = N3.frac (16129230806789076121513420409035794984219992770637685366694284349198372607631523888456296343181109939657679302381049) (515426597024495638115552987701708695323729378838630359136861284744701461136231664206842435527309292800158191537551885291001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (515426597024495638115552987701708695323729378838630359136861284744701461136231664206842435527309292800158191537551885291001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (515426597024495638115552987701708695323729378838630359136861284744701461136231664206842435527309292800158191537551885291001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16129230806789076121513420409035794984219992770637685366694284349198372607631523888456296343181109939657679302381049 : Int) * 515426597024495638115552987701708695323729378838630359136861284744701461136231664206842435527309292800158191537551885291001 = (16129230806789076121513420409035794984219992770637685366694284349198372607631523888456296343181109939657679302381049 : Int) * 515426597024495638115552987701708695323729378838630359136861284744701461136231664206842435527309292800158191537551885291001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082F02LogP4 * (q11EdgeS005G037082F02LogY ^ 2)) = q11EdgeS005G037082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F02LogY ^ 2) 4 q11EdgeS005G037082F02LogP4 q11EdgeS005G037082F02LogP5 q11EdgeS005G037082F02LogP4_exact hBridge19
theorem q11EdgeS005G037082F02LogP6_exact : (q11EdgeS005G037082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G037082F02LogP6 := by
  have hBridge1 : q11EdgeS005G037082F02LogP6 = N3.frac (1774746743564664440618010502708668666712351471585728762634368010218247879530466248783663761872583775691424494601203066378627428011806889041) (1797215644011042741824070474209541717120351895345627384805850064695217865422739684491750699587196731616896213483453946582831684038288313105752069201) := by simp only [q11EdgeS005G037082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082F02LogP5 = N3.frac (16129230806789076121513420409035794984219992770637685366694284349198372607631523888456296343181109939657679302381049) (515426597024495638115552987701708695323729378838630359136861284744701461136231664206842435527309292800158191537551885291001) := by simp only [q11EdgeS005G037082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F02LogY = N3.frac (-331712139653) (1867311115899) := by simp only [q11EdgeS005G037082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1867311115899 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1867311115899 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3486850803559968610578201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-331712139653 : Int) * (-331712139653 : Int) * (3486850803559968610578201 : Int) = (110032943593171374960409 : Int) * 1867311115899 * 1867311115899 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogY) = N3.frac (110032943593171374960409) (3486850803559968610578201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F02LogY ^ 2) = (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogY) := pow_two q11EdgeS005G037082F02LogY
  have hBridge10 : (q11EdgeS005G037082F02LogY ^ 2) = N3.frac (110032943593171374960409) (3486850803559968610578201) := hBridge9.trans hBridge8
  have hInt11 : (515426597024495638115552987701708695323729378838630359136861284744701461136231664206842435527309292800158191537551885291001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3486850803559968610578201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1797215644011042741824070474209541717120351895345627384805850064695217865422739684491750699587196731616896213483453946582831684038288313105752069201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16129230806789076121513420409035794984219992770637685366694284349198372607631523888456296343181109939657679302381049 : Int) * (110032943593171374960409 : Int) * (1797215644011042741824070474209541717120351895345627384805850064695217865422739684491750699587196731616896213483453946582831684038288313105752069201 : Int) = (1774746743564664440618010502708668666712351471585728762634368010218247879530466248783663761872583775691424494601203066378627428011806889041 : Int) * 515426597024495638115552987701708695323729378838630359136861284744701461136231664206842435527309292800158191537551885291001 * 3486850803559968610578201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F02LogP5 * (q11EdgeS005G037082F02LogY ^ 2)) = N3.frac (1774746743564664440618010502708668666712351471585728762634368010218247879530466248783663761872583775691424494601203066378627428011806889041) (1797215644011042741824070474209541717120351895345627384805850064695217865422739684491750699587196731616896213483453946582831684038288313105752069201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1797215644011042741824070474209541717120351895345627384805850064695217865422739684491750699587196731616896213483453946582831684038288313105752069201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1797215644011042741824070474209541717120351895345627384805850064695217865422739684491750699587196731616896213483453946582831684038288313105752069201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1774746743564664440618010502708668666712351471585728762634368010218247879530466248783663761872583775691424494601203066378627428011806889041 : Int) * 1797215644011042741824070474209541717120351895345627384805850064695217865422739684491750699587196731616896213483453946582831684038288313105752069201 = (1774746743564664440618010502708668666712351471585728762634368010218247879530466248783663761872583775691424494601203066378627428011806889041 : Int) * 1797215644011042741824070474209541717120351895345627384805850064695217865422739684491750699587196731616896213483453946582831684038288313105752069201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082F02LogP5 * (q11EdgeS005G037082F02LogY ^ 2)) = q11EdgeS005G037082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F02LogY ^ 2) 5 q11EdgeS005G037082F02LogP5 q11EdgeS005G037082F02LogP6 q11EdgeS005G037082F02LogP5_exact hBridge19
def q11EdgeS005G037082F02LogPositive : QI := ⟨((945771739201 : Rat) / 549755813888), ((1891543479201 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G037082F02LogPositive_exact : logPos q11EdgeS005G037082F02LogArgument q11EdgeS005G037082F02LogK = q11EdgeS005G037082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G037082F02LogArgument q11EdgeS005G037082F02LogK q11EdgeS005G037082F02LogDown q11EdgeS005G037082F02LogUp q11EdgeS005G037082F02LogY q11EdgeS005G037082F02LogH0 q11EdgeS005G037082F02LogP6 q11EdgeS005G037082F02LogPositive
    q11EdgeS005G037082F02LogDown_exact q11EdgeS005G037082F02LogUp_exact q11EdgeS005G037082F02LogY_exact q11EdgeS005G037082F02LogH0_exact q11EdgeS005G037082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082F02LogDown = N3.frac (767799488123) (1099511627776) := by simp only [q11EdgeS005G037082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082F02LogUp = N3.frac (191949872031) (274877906944) := by simp only [q11EdgeS005G037082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G037082F02LogY = N3.frac (-331712139653) (1867311115899) := by simp only [q11EdgeS005G037082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G037082F02LogH0 = N3.frac (22285225194962375272475421973529632204257248548404719220655404626771040777364879443562407692060631044182409839108898405924428) (22048804428270091186054211140573094188848423428096965363076843847412229170827687857737148630890453080895655971328608426337265) := by simp only [q11EdgeS005G037082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G037082F02LogP6 = N3.frac (1774746743564664440618010502708668666712351471585728762634368010218247879530466248783663761872583775691424494601203066378627428011806889041) (1797215644011042741824070474209541717120351895345627384805850064695217865422739684491750699587196731616896213483453946582831684038288313105752069201) := by simp only [q11EdgeS005G037082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (767799488123 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G037082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1867311115899 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-331712139653 : Int) * 1 < (0 : Int) * 1867311115899 := by decide +kernel
  have hBridge16 : q11EdgeS005G037082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G037082F02LogY) = N3.frac (331712139653) (1867311115899) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-331712139653) (1867311115899))
  have hInt18 : (1867311115899 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (22048804428270091186054211140573094188848423428096965363076843847412229170827687857737148630890453080895655971328608426337265 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (41171977601191836674797373431611702064153781793286599382102572976798302136437369311077207770974472004512969870203226550206652648477676235 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-331712139653 : Int) * (22285225194962375272475421973529632204257248548404719220655404626771040777364879443562407692060631044182409839108898405924428 : Int) * (41171977601191836674797373431611702064153781793286599382102572976798302136437369311077207770974472004512969870203226550206652648477676235 : Int) = (-7392279732069913578463961100693566227072306651625957752486298901744697820797416571320482312169737464271142745756572169100992943300143484 : Int) * 1867311115899 * 22048804428270091186054211140573094188848423428096965363076843847412229170827687857737148630890453080895655971328608426337265 := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogH0) = N3.frac (-7392279732069913578463961100693566227072306651625957752486298901744697820797416571320482312169737464271142745756572169100992943300143484) (41171977601191836674797373431611702064153781793286599382102572976798302136437369311077207770974472004512969870203226550206652648477676235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (41171977601191836674797373431611702064153781793286599382102572976798302136437369311077207770974472004512969870203226550206652648477676235 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (41171977601191836674797373431611702064153781793286599382102572976798302136437369311077207770974472004512969870203226550206652648477676235 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-7392279732069913578463961100693566227072306651625957752486298901744697820797416571320482312169737464271142745756572169100992943300143484 : Int) * (41171977601191836674797373431611702064153781793286599382102572976798302136437369311077207770974472004512969870203226550206652648477676235 : Int) = (-14784559464139827156927922201387132454144613303251915504972597803489395641594833142640964624339474928542285491513144338201985886600286968 : Int) * 1 * 41171977601191836674797373431611702064153781793286599382102572976798302136437369311077207770974472004512969870203226550206652648477676235 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogH0)) = N3.frac (-14784559464139827156927922201387132454144613303251915504972597803489395641594833142640964624339474928542285491513144338201985886600286968) (41171977601191836674797373431611702064153781793286599382102572976798302136437369311077207770974472004512969870203226550206652648477676235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1867311115899 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1797215644011042741824070474209541717120351895345627384805850064695217865422739684491750699587196731616896213483453946582831684038288313105752069201 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3355960749729400158514089595934637443749396890581403136212064961769308615611456847618082183506282247568792082962656118966362969756829536587392202735347579326699 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (331712139653 : Int) * (1774746743564664440618010502708668666712351471585728762634368010218247879530466248783663761872583775691424494601203066378627428011806889041 : Int) * (3355960749729400158514089595934637443749396890581403136212064961769308615611456847618082183506282247568792082962656118966362969756829536587392202735347579326699 : Int) = (588705039650028949962364625501518635546192843722665320672750369582911171623781140384729715163273846194095828587659216096399090375108690910435667242773 : Int) * 1867311115899 * 1797215644011042741824070474209541717120351895345627384805850064695217865422739684491750699587196731616896213483453946582831684038288313105752069201 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G037082F02LogY) * q11EdgeS005G037082F02LogP6) = N3.frac (588705039650028949962364625501518635546192843722665320672750369582911171623781140384729715163273846194095828587659216096399090375108690910435667242773) (3355960749729400158514089595934637443749396890581403136212064961769308615611456847618082183506282247568792082962656118966362969756829536587392202735347579326699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1867311115899 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1867311115899 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3486850803559968610578201 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-331712139653 : Int) * (-331712139653 : Int) * (3486850803559968610578201 : Int) = (110032943593171374960409 : Int) * 1867311115899 * 1867311115899 := by decide +kernel
  have hBridge37 : (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogY) = N3.frac (110032943593171374960409) (3486850803559968610578201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G037082F02LogY ^ 2) = (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogY) := pow_two q11EdgeS005G037082F02LogY
  have hBridge39 : (q11EdgeS005G037082F02LogY ^ 2) = N3.frac (110032943593171374960409) (3486850803559968610578201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3486850803559968610578201 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3486850803559968610578201 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3486850803559968610578201 - (110032943593171374960409 : Int) * 1) * (3486850803559968610578201 : Int) = (3376817859966797235617792 : Int) * 1 * 3486850803559968610578201 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G037082F02LogY ^ 2)) = N3.frac (3376817859966797235617792) (3486850803559968610578201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3355960749729400158514089595934637443749396890581403136212064961769308615611456847618082183506282247568792082962656118966362969756829536587392202735347579326699 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3486850803559968610578201 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (3250058243233033119698576055540460815558609229674292065810923822447787042257652321365652307082588419570813286983443315777435969417507392787119849483334485803008 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3376817859966797235617792 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (588705039650028949962364625501518635546192843722665320672750369582911171623781140384729715163273846194095828587659216096399090375108690910435667242773 : Int) * 3486850803559968610578201 * (3250058243233033119698576055540460815558609229674292065810923822447787042257652321365652307082588419570813286983443315777435969417507392787119849483334485803008 : Int) = (588705039650028949962364625501518635546192843722665320672750369582911171623781140384729715163273846194095828587659216096399090375108690910435667242773 : Int) * 3355960749729400158514089595934637443749396890581403136212064961769308615611456847618082183506282247568792082962656118966362969756829536587392202735347579326699 * (3376817859966797235617792 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G037082F02LogY) * q11EdgeS005G037082F02LogP6) / ((1 : Rat) - (q11EdgeS005G037082F02LogY ^ 2))) = N3.frac (588705039650028949962364625501518635546192843722665320672750369582911171623781140384729715163273846194095828587659216096399090375108690910435667242773) (3250058243233033119698576055540460815558609229674292065810923822447787042257652321365652307082588419570813286983443315777435969417507392787119849483334485803008) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3250058243233033119698576055540460815558609229674292065810923822447787042257652321365652307082588419570813286983443315777435969417507392787119849483334485803008 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1625029121616516559849288027770230407779304614837146032905461911223893521128826160682826153541294209785406643491721657888717984708753696393559924741667242901504 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (588705039650028949962364625501518635546192843722665320672750369582911171623781140384729715163273846194095828587659216096399090375108690910435667242773 : Int) * (1625029121616516559849288027770230407779304614837146032905461911223893521128826160682826153541294209785406643491721657888717984708753696393559924741667242901504 : Int) = (588705039650028949962364625501518635546192843722665320672750369582911171623781140384729715163273846194095828587659216096399090375108690910435667242773 : Int) * 1 * 3250058243233033119698576055540460815558609229674292065810923822447787042257652321365652307082588419570813286983443315777435969417507392787119849483334485803008 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G037082F02LogY) * q11EdgeS005G037082F02LogP6) / ((1 : Rat) - (q11EdgeS005G037082F02LogY ^ 2)))) = N3.frac (588705039650028949962364625501518635546192843722665320672750369582911171623781140384729715163273846194095828587659216096399090375108690910435667242773) (1625029121616516559849288027770230407779304614837146032905461911223893521128826160682826153541294209785406643491721657888717984708753696393559924741667242901504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS005G037082F02LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G037082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G037082F02LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G037082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((191949872031 : Int) * 1099511627776 - (767799488123 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G037082F02LogUp - q11EdgeS005G037082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (767799488123 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (767799488123 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (767799488123 : Int) = (1 : Int) * 1099511627776 * (767799488123 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G037082F02LogUp - q11EdgeS005G037082F02LogDown) / q11EdgeS005G037082F02LogDown) = N3.frac (1) (767799488123) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (41171977601191836674797373431611702064153781793286599382102572976798302136437369311077207770974472004512969870203226550206652648477676235 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1625029121616516559849288027770230407779304614837146032905461911223893521128826160682826153541294209785406643491721657888717984708753696393559924741667242901504 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (625636211822358875541975890691538706995032276712301222668602835821199005634598071862888069113398270767381557744312838287156424112870173111520571025541888517079040 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-14784559464139827156927922201387132454144613303251915504972597803489395641594833142640964624339474928542285491513144338201985886600286968 : Int) * 1625029121616516559849288027770230407779304614837146032905461911223893521128826160682826153541294209785406643491721657888717984708753696393559924741667242901504 - (588705039650028949962364625501518635546192843722665320672750369582911171623781140384729715163273846194095828587659216096399090375108690910435667242773 : Int) * 41171977601191836674797373431611702064153781793286599382102572976798302136437369311077207770974472004512969870203226550206652648477676235) * (625636211822358875541975890691538706995032276712301222668602835821199005634598071862888069113398270767381557744312838287156424112870173111520571025541888517079040 : Int) = (-224661440252769733629262081421086009014758338957582585514179118639287975636593617068510859737793484506401945922207665211165044685394869842192952955273472737873557 : Int) * 41171977601191836674797373431611702064153781793286599382102572976798302136437369311077207770974472004512969870203226550206652648477676235 * 1625029121616516559849288027770230407779304614837146032905461911223893521128826160682826153541294209785406643491721657888717984708753696393559924741667242901504 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G037082F02LogY) * q11EdgeS005G037082F02LogP6) / ((1 : Rat) - (q11EdgeS005G037082F02LogY ^ 2))))) = N3.frac (-224661440252769733629262081421086009014758338957582585514179118639287975636593617068510859737793484506401945922207665211165044685394869842192952955273472737873557) (625636211822358875541975890691538706995032276712301222668602835821199005634598071862888069113398270767381557744312838287156424112870173111520571025541888517079040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G037082F02LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (625636211822358875541975890691538706995032276712301222668602835821199005634598071862888069113398270767381557744312838287156424112870173111520571025541888517079040 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (59665318662868392519185628003267164897444942160825845972881587583656216205081755815781409179057910038698344969207080677714960490500466643478448011926831104000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-224661440252769733629262081421086009014758338957582585514179118639287975636593617068510859737793484506401945922207665211165044685394869842192952955273472737873557 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 625636211822358875541975890691538706995032276712301222668602835821199005634598071862888069113398270767381557744312838287156424112870173111520571025541888517079040) * (59665318662868392519185628003267164897444942160825845972881587583656216205081755815781409179057910038698344969207080677714960490500466643478448011926831104000000000000000000000 : Int) = (102645157679543361625143440377607589329059961801075702409021156957716745124019475961787892047508929697826134589844492590386065150547683843972690720024199545418008000058424665979 : Int) * 625636211822358875541975890691538706995032276712301222668602835821199005634598071862888069113398270767381557744312838287156424112870173111520571025541888517079040 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G037082F02LogY) * q11EdgeS005G037082F02LogP6) / ((1 : Rat) - (q11EdgeS005G037082F02LogY ^ 2))))) + ((q11EdgeS005G037082F02LogK : Rat) * L2.lo)) = N3.frac (102645157679543361625143440377607589329059961801075702409021156957716745124019475961787892047508929697826134589844492590386065150547683843972690720024199545418008000058424665979) (59665318662868392519185628003267164897444942160825845972881587583656216205081755815781409179057910038698344969207080677714960490500466643478448011926831104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (41171977601191836674797373431611702064153781793286599382102572976798302136437369311077207770974472004512969870203226550206652648477676235 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1625029121616516559849288027770230407779304614837146032905461911223893521128826160682826153541294209785406643491721657888717984708753696393559924741667242901504 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (625636211822358875541975890691538706995032276712301222668602835821199005634598071862888069113398270767381557744312838287156424112870173111520571025541888517079040 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-14784559464139827156927922201387132454144613303251915504972597803489395641594833142640964624339474928542285491513144338201985886600286968 : Int) * 1625029121616516559849288027770230407779304614837146032905461911223893521128826160682826153541294209785406643491721657888717984708753696393559924741667242901504 + (588705039650028949962364625501518635546192843722665320672750369582911171623781140384729715163273846194095828587659216096399090375108690910435667242773 : Int) * 41171977601191836674797373431611702064153781793286599382102572976798302136437369311077207770974472004512969870203226550206652648477676235) * (625636211822358875541975890691538706995032276712301222668602835821199005634598071862888069113398270767381557744312838287156424112870173111520571025541888517079040 : Int) = (-224661439799466853098739789950065247378588989587014095847726821721270191057752014918199381641551603830681084352753877198667448291167570253359260954238008960938347 : Int) * 41171977601191836674797373431611702064153781793286599382102572976798302136437369311077207770974472004512969870203226550206652648477676235 * 1625029121616516559849288027770230407779304614837146032905461911223893521128826160682826153541294209785406643491721657888717984708753696393559924741667242901504 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082F02LogY) * q11EdgeS005G037082F02LogP6) / ((1 : Rat) - (q11EdgeS005G037082F02LogY ^ 2))))) = N3.frac (-224661439799466853098739789950065247378588989587014095847726821721270191057752014918199381641551603830681084352753877198667448291167570253359260954238008960938347) (625636211822358875541975890691538706995032276712301222668602835821199005634598071862888069113398270767381557744312838287156424112870173111520571025541888517079040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (625636211822358875541975890691538706995032276712301222668602835821199005634598071862888069113398270767381557744312838287156424112870173111520571025541888517079040 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (767799488123 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (625636211822358875541975890691538706995032276712301222668602835821199005634598071862888069113398270767381557744312838287156424112870173111520571025541888517079040 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-224661439799466853098739789950065247378588989587014095847726821721270191057752014918199381641551603830681084352753877198667448291167570253359260954238008960938347 : Int) * 767799488123 + (1 : Int) * 625636211822358875541975890691538706995032276712301222668602835821199005634598071862888069113398270767381557744312838287156424112870173111520571025541888517079040) * (625636211822358875541975890691538706995032276712301222668602835821199005634598071862888069113398270767381557744312838287156424112870173111520571025541888517079040 : Int) = (-224661439798652009872741007884266154664687296671082997899335410219031133533079902959067770054843043999044096583004241650505806816012959935790446550378239261077867 : Int) * 625636211822358875541975890691538706995032276712301222668602835821199005634598071862888069113398270767381557744312838287156424112870173111520571025541888517079040 * 767799488123 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082F02LogY) * q11EdgeS005G037082F02LogP6) / ((1 : Rat) - (q11EdgeS005G037082F02LogY ^ 2))))) + ((q11EdgeS005G037082F02LogUp - q11EdgeS005G037082F02LogDown) / q11EdgeS005G037082F02LogDown)) = N3.frac (-224661439798652009872741007884266154664687296671082997899335410219031133533079902959067770054843043999044096583004241650505806816012959935790446550378239261077867) (625636211822358875541975890691538706995032276712301222668602835821199005634598071862888069113398270767381557744312838287156424112870173111520571025541888517079040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G037082F02LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (625636211822358875541975890691538706995032276712301222668602835821199005634598071862888069113398270767381557744312838287156424112870173111520571025541888517079040 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (59665318662868392519185628003267164897444942160825845972881587583656216205081755815781409179057910038698344969207080677714960490500466643478448011926831104000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-224661439798652009872741007884266154664687296671082997899335410219031133533079902959067770054843043999044096583004241650505806816012959935790446550378239261077867 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 625636211822358875541975890691538706995032276712301222668602835821199005634598071862888069113398270767381557744312838287156424112870173111520571025541888517079040) * (59665318662868392519185628003267164897444942160825845972881587583656216205081755815781409179057910038698344969207080677714960490500466643478448011926831104000000000000000000000 : Int) = (102645157722851402602468687395686100660303187848455597021889352038511436760249899184988374101251742304918659456572666644814297586023495651725679123080710851811655357338834065541 : Int) * 625636211822358875541975890691538706995032276712301222668602835821199005634598071862888069113398270767381557744312838287156424112870173111520571025541888517079040 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082F02LogY) * q11EdgeS005G037082F02LogP6) / ((1 : Rat) - (q11EdgeS005G037082F02LogY ^ 2))))) + ((q11EdgeS005G037082F02LogUp - q11EdgeS005G037082F02LogDown) / q11EdgeS005G037082F02LogDown)) + ((q11EdgeS005G037082F02LogK : Rat) * L2.hi)) = N3.frac (102645157722851402602468687395686100660303187848455597021889352038511436760249899184988374101251742304918659456572666644814297586023495651725679123080710851811655357338834065541) (59665318662868392519185628003267164897444942160825845972881587583656216205081755815781409179057910038698344969207080677714960490500466643478448011926831104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (59665318662868392519185628003267164897444942160825845972881587583656216205081755815781409179057910038698344969207080677714960490500466643478448011926831104000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1891543478402 : Int) * 59665318662868392519185628003267164897444942160825845972881587583656216205081755815781409179057910038698344969207080677714960490500466643478448011926831104000000000000000000000 ≤ (102645157679543361625143440377607589329059961801075702409021156957716745124019475961787892047508929697826134589844492590386065150547683843972690720024199545418008000058424665979 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (102645157679543361625143440377607589329059961801075702409021156957716745124019475961787892047508929697826134589844492590386065150547683843972690720024199545418008000058424665979 : Int) * 1099511627776 < ((1891543478402 : Int)+1) * 59665318662868392519185628003267164897444942160825845972881587583656216205081755815781409179057910038698344969207080677714960490500466643478448011926831104000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G037082F02LogY) * q11EdgeS005G037082F02LogP6) / ((1 : Rat) - (q11EdgeS005G037082F02LogY ^ 2))))) + ((q11EdgeS005G037082F02LogK : Rat) * L2.lo))) = N3.frac (1891543478402) 1099511627776 := root129_rdn_cert (1891543478402 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (59665318662868392519185628003267164897444942160825845972881587583656216205081755815781409179057910038698344969207080677714960490500466643478448011926831104000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1891543479201 : Int)-1) * 59665318662868392519185628003267164897444942160825845972881587583656216205081755815781409179057910038698344969207080677714960490500466643478448011926831104000000000000000000000 < (102645157722851402602468687395686100660303187848455597021889352038511436760249899184988374101251742304918659456572666644814297586023495651725679123080710851811655357338834065541 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (102645157722851402602468687395686100660303187848455597021889352038511436760249899184988374101251742304918659456572666644814297586023495651725679123080710851811655357338834065541 : Int) * 1099511627776 ≤ (1891543479201 : Int) * 59665318662868392519185628003267164897444942160825845972881587583656216205081755815781409179057910038698344969207080677714960490500466643478448011926831104000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082F02LogY) * q11EdgeS005G037082F02LogP6) / ((1 : Rat) - (q11EdgeS005G037082F02LogY ^ 2))))) + ((q11EdgeS005G037082F02LogUp - q11EdgeS005G037082F02LogDown) / q11EdgeS005G037082F02LogDown)) + ((q11EdgeS005G037082F02LogK : Rat) * L2.hi))) = N3.frac (1891543479201) 1099511627776 := root129_rup_cert (1891543479201 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G037082F02LogPositive.lo = N3.frac (945771739201) (549755813888) := by simp only [q11EdgeS005G037082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G037082F02LogPositive.hi = N3.frac (1891543479201) (1099511627776) := by simp only [q11EdgeS005G037082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1891543478402 : Int) * 549755813888 = (945771739201 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G037082F02LogY) * q11EdgeS005G037082F02LogP6) / ((1 : Rat) - (q11EdgeS005G037082F02LogY ^ 2))))) + ((q11EdgeS005G037082F02LogK : Rat) * L2.lo))) = q11EdgeS005G037082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1891543479201 : Int) * 1099511627776 = (1891543479201 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G037082F02LogY * q11EdgeS005G037082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082F02LogY) * q11EdgeS005G037082F02LogP6) / ((1 : Rat) - (q11EdgeS005G037082F02LogY ^ 2))))) + ((q11EdgeS005G037082F02LogUp - q11EdgeS005G037082F02LogDown) / q11EdgeS005G037082F02LogDown)) + ((q11EdgeS005G037082F02LogK : Rat) * L2.hi))) = q11EdgeS005G037082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G037082F02LogValue : QI := ⟨((945771739201 : Rat) / 549755813888), ((1891543479201 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G037082F02LogValue_exact : logI q11EdgeS005G037082F02LogArgument = q11EdgeS005G037082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G037082F02LogArgument q11EdgeS005G037082F02LogK q11EdgeS005G037082F02LogPositive q11EdgeS005G037082F02LogValue q11EdgeS005G037082F02LogK_exact q11EdgeS005G037082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082F02LogArgument = N3.frac (3858411809898888471969110930744507077378201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (690670011401458990954349657763480025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 690670011401458990954349657763480025000000 < (3858411809898888471969110930744507077378201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G037082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G037082F02LogPositive.lo = N3.frac (945771739201) (549755813888) := by simp only [q11EdgeS005G037082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G037082F02LogPositive.hi = N3.frac (1891543479201) (1099511627776) := by simp only [q11EdgeS005G037082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G037082F02LogValue.lo = N3.frac (945771739201) (549755813888) := by simp only [q11EdgeS005G037082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G037082F02LogValue.hi = N3.frac (1891543479201) (1099511627776) := by simp only [q11EdgeS005G037082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (945771739201 : Int) * 549755813888 = (945771739201 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G037082F02LogPositive.lo = q11EdgeS005G037082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1891543479201 : Int) * 1099511627776 = (1891543479201 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G037082F02LogPositive.hi = q11EdgeS005G037082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G037082F02AtanMagnitude : Rat := ((1960827293461396622149 : Rat) / 116482338213750000000)
def q11EdgeS005G037082F02AtanReduced : Rat := ((116482338213750000000 : Rat) / 1960827293461396622149)
def q11EdgeS005G037082F02AtanRatio : Rat := ((116482338213750000000 : Rat) / 1960827293461396622149)
def q11EdgeS005G037082F02AtanDown : Rat := ((65316147793 : Rat) / 1099511627776)
def q11EdgeS005G037082F02AtanUp : Rat := ((32658073897 : Rat) / 549755813888)
def q11EdgeS005G037082F02AtanIndex : Nat := 0
theorem q11EdgeS005G037082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G037082F02AtanArgument = q11EdgeS005G037082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G037082F02AtanArgument = N3.frac (1960827293461396622149) (116482338213750000000) := by simp only [q11EdgeS005G037082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (116482338213750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 116482338213750000000 ≤ (1960827293461396622149 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G037082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G037082F02AtanMagnitude = N3.frac (1960827293461396622149) (116482338213750000000) := by simp only [q11EdgeS005G037082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1960827293461396622149 : Int) * 116482338213750000000 = (1960827293461396622149 : Int) * 116482338213750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G037082F02AtanArgument = q11EdgeS005G037082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G037082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G037082F02AtanMagnitude = q11EdgeS005G037082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G037082F02AtanMagnitude = N3.frac (1960827293461396622149) (116482338213750000000) := by simp only [q11EdgeS005G037082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (116482338213750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 116482338213750000000 < (1960827293461396622149 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G037082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1960827293461396622149 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1960827293461396622149 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 116482338213750000000 * (1960827293461396622149 : Int) = (116482338213750000000 : Int) * 1 * (1960827293461396622149 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G037082F02AtanMagnitude) = N3.frac (116482338213750000000) (1960827293461396622149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G037082F02AtanReduced = N3.frac (116482338213750000000) (1960827293461396622149) := by simp only [q11EdgeS005G037082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (1960827293461396622149 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1960827293461396622149 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (116482338213750000000 : Int) * 1960827293461396622149 = (116482338213750000000 : Int) * 1960827293461396622149 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G037082F02AtanMagnitude) = q11EdgeS005G037082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G037082F02AtanIndex_exact : atIdx q11EdgeS005G037082F02AtanReduced = q11EdgeS005G037082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G037082F02AtanReduced = N3.frac (116482338213750000000) (1960827293461396622149) := by simp only [q11EdgeS005G037082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1960827293461396622149 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (116482338213750000000 : Int) * 8 < (1 : Int) * 1960827293461396622149 := by decide +kernel
  have hBridge13 : q11EdgeS005G037082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G037082F02AtanIndex]
theorem q11EdgeS005G037082F02AtanRatio_exact : (q11EdgeS005G037082F02AtanReduced - (q11EdgeS005G037082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G037082F02AtanReduced * ((q11EdgeS005G037082F02AtanIndex : Rat) / 4)) = q11EdgeS005G037082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G037082F02AtanReduced = N3.frac (116482338213750000000) (1960827293461396622149) := by simp only [q11EdgeS005G037082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G037082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G037082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G037082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G037082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1960827293461396622149 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1960827293461396622149 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((116482338213750000000 : Int) * 1 - (0 : Int) * 1960827293461396622149) * (1960827293461396622149 : Int) = (116482338213750000000 : Int) * 1960827293461396622149 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G037082F02AtanReduced - ((q11EdgeS005G037082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (116482338213750000000) (1960827293461396622149) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1960827293461396622149 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (116482338213750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1960827293461396622149 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082F02AtanReduced * ((q11EdgeS005G037082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G037082F02AtanReduced * ((q11EdgeS005G037082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1960827293461396622149 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1960827293461396622149 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (116482338213750000000 : Int) * 1 * (1960827293461396622149 : Int) = (116482338213750000000 : Int) * 1960827293461396622149 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G037082F02AtanReduced - ((q11EdgeS005G037082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G037082F02AtanReduced * ((q11EdgeS005G037082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (116482338213750000000) (1960827293461396622149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G037082F02AtanRatio = N3.frac (116482338213750000000) (1960827293461396622149) := by simp only [q11EdgeS005G037082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1960827293461396622149 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1960827293461396622149 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (116482338213750000000 : Int) * 1960827293461396622149 = (116482338213750000000 : Int) * 1960827293461396622149 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G037082F02AtanReduced - ((q11EdgeS005G037082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G037082F02AtanReduced * ((q11EdgeS005G037082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G037082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G037082F02AtanDown_exact : rdn q11EdgeS005G037082F02AtanRatio = q11EdgeS005G037082F02AtanDown := by
  have hBridge1 : q11EdgeS005G037082F02AtanRatio = N3.frac (116482338213750000000) (1960827293461396622149) := by simp only [q11EdgeS005G037082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1960827293461396622149 : Nat) := by decide +kernel
  have hInt3 : (65316147793 : Int) * 1960827293461396622149 ≤ (116482338213750000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (116482338213750000000 : Int) * 1099511627776 < ((65316147793 : Int)+1) * 1960827293461396622149 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G037082F02AtanRatio) = N3.frac (65316147793) 1099511627776 := root129_rdn_cert (65316147793 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G037082F02AtanDown = N3.frac (65316147793) (1099511627776) := by simp only [q11EdgeS005G037082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (65316147793 : Int) * 1099511627776 = (65316147793 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G037082F02AtanRatio) = q11EdgeS005G037082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G037082F02AtanUp_exact : rup q11EdgeS005G037082F02AtanRatio = q11EdgeS005G037082F02AtanUp := by
  have hBridge1 : q11EdgeS005G037082F02AtanRatio = N3.frac (116482338213750000000) (1960827293461396622149) := by simp only [q11EdgeS005G037082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1960827293461396622149 : Nat) := by decide +kernel
  have hInt3 : ((65316147794 : Int)-1) * 1960827293461396622149 < (116482338213750000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (116482338213750000000 : Int) * 1099511627776 ≤ (65316147794 : Int) * 1960827293461396622149 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G037082F02AtanRatio) = N3.frac (65316147794) 1099511627776 := root129_rup_cert (65316147794 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G037082F02AtanUp = N3.frac (32658073897) (549755813888) := by simp only [q11EdgeS005G037082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (65316147794 : Int) * 549755813888 = (32658073897 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G037082F02AtanRatio) = q11EdgeS005G037082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G037082F02AtanH0 : Rat := ((8936993065894719716316105618230966257795190095190854486859269211966374661931688762086056974997099428549157298174236609061733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G037082F02AtanH1 : Rat := ((2461854516473631487141072338448137735523803158595110648687242541285727054517500176619797236860000443 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G037082F02AtanH2 : Rat := ((1221347109342524090047505655604791775129367337194964807634774675955830546213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G037082F02AtanH3 : Rat := ((144292679813865672214960070833743574928704791261439 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G037082F02AtanH4 : Rat := ((13259788223298267752830295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G037082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G037082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G037082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G037082F02AtanP1 : Rat := ((4266199162517018770849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G037082F02AtanP2 : Rat := ((18200455294260912338135856066486210772180801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G037082F02AtanP3 : Rat := ((77646767133804344651441601293964427652302186854529222896216270049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G037082F02AtanP4 : Rat := ((331256572918390073127857394521193460944971033236683050016992488644162382771609433001601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G037082F02AtanP5 : Rat := ((1413206513962693490533102111758306989259618260166916585274036837431597918614633826142465893802343565669129249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G037082F02AtanP6 : Rat := ((6029020446331238563379967107160477495686412531716211193642452606700508092235927020021966406449534793069323008631346456542094462401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G037082F02AtanH6_exact : hsum (-q11EdgeS005G037082F02AtanDown ^ 2) 6 0 = q11EdgeS005G037082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G037082F02AtanDown = N3.frac (65316147793) (1099511627776) := by simp only [q11EdgeS005G037082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65316147793 : Int) * (65316147793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4266199162517018770849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanDown) = N3.frac (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F02AtanDown ^ 2) = (q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanDown) := pow_two q11EdgeS005G037082F02AtanDown
  have hBridge8 : (q11EdgeS005G037082F02AtanDown ^ 2) = N3.frac (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F02AtanDown ^ 2)) = N3.frac (-4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G037082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G037082F02AtanH5_exact : hsum (-q11EdgeS005G037082F02AtanDown ^ 2) 5 1 = q11EdgeS005G037082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G037082F02AtanDown = N3.frac (65316147793) (1099511627776) := by simp only [q11EdgeS005G037082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65316147793 : Int) * (65316147793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4266199162517018770849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanDown) = N3.frac (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F02AtanDown ^ 2) = (q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanDown) := pow_two q11EdgeS005G037082F02AtanDown
  have hBridge8 : (q11EdgeS005G037082F02AtanDown ^ 2) = N3.frac (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F02AtanDown ^ 2)) = N3.frac (-4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4266199162517018770849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G037082F02AtanDown ^ 2)) * q11EdgeS005G037082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G037082F02AtanDown ^ 2)) * q11EdgeS005G037082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G037082F02AtanDown ^ 2)) * q11EdgeS005G037082F02AtanH6)) = q11EdgeS005G037082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082F02AtanDown ^ 2) 5 0 q11EdgeS005G037082F02AtanH6 q11EdgeS005G037082F02AtanH5 q11EdgeS005G037082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ade081af18c9a431 : q11EdgeS005G037082F02AtanH4 = N3.frac (13259788223298267752830295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G037082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F02AtanH4_exact : hsum (-q11EdgeS005G037082F02AtanDown ^ 2) 4 2 = q11EdgeS005G037082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G037082F02AtanDown = N3.frac (65316147793) (1099511627776) := by simp only [q11EdgeS005G037082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65316147793 : Int) * (65316147793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4266199162517018770849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanDown) = N3.frac (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F02AtanDown ^ 2) = (q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanDown) := pow_two q11EdgeS005G037082F02AtanDown
  have hBridge8 : (q11EdgeS005G037082F02AtanDown ^ 2) = N3.frac (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F02AtanDown ^ 2)) = N3.frac (-4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F02AtanH4 = N3.frac (13259788223298267752830295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ade081af18c9a431
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4266199162517018770849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4266199162517018770849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G037082F02AtanDown ^ 2)) * q11EdgeS005G037082F02AtanH5) = N3.frac (-4266199162517018770849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4266199162517018770849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13259788223298267752830295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G037082F02AtanDown ^ 2)) * q11EdgeS005G037082F02AtanH5)) = N3.frac (13259788223298267752830295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13259788223298267752830295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13259788223298267752830295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G037082F02AtanDown ^ 2)) * q11EdgeS005G037082F02AtanH5)) = q11EdgeS005G037082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082F02AtanDown ^ 2) 4 1 q11EdgeS005G037082F02AtanH5 q11EdgeS005G037082F02AtanH4 q11EdgeS005G037082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_faaf01a2112effa2 : q11EdgeS005G037082F02AtanH3 = N3.frac (144292679813865672214960070833743574928704791261439) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G037082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F02AtanH3_exact : hsum (-q11EdgeS005G037082F02AtanDown ^ 2) 3 3 = q11EdgeS005G037082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G037082F02AtanDown = N3.frac (65316147793) (1099511627776) := by simp only [q11EdgeS005G037082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65316147793 : Int) * (65316147793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4266199162517018770849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanDown) = N3.frac (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F02AtanDown ^ 2) = (q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanDown) := pow_two q11EdgeS005G037082F02AtanDown
  have hBridge8 : (q11EdgeS005G037082F02AtanDown ^ 2) = N3.frac (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F02AtanDown ^ 2)) = N3.frac (-4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F02AtanH3 = N3.frac (144292679813865672214960070833743574928704791261439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_faaf01a2112effa2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082F02AtanH4 = N3.frac (13259788223298267752830295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ade081af18c9a431
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4266199162517018770849 : Int) * (13259788223298267752830295 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-56568897413388098172103943595492002461790070455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082F02AtanDown ^ 2)) * q11EdgeS005G037082F02AtanH4) = N3.frac (-56568897413388098172103943595492002461790070455) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-56568897413388098172103943595492002461790070455 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144292679813865672214960070833743574928704791261439 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G037082F02AtanDown ^ 2)) * q11EdgeS005G037082F02AtanH4)) = N3.frac (144292679813865672214960070833743574928704791261439) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144292679813865672214960070833743574928704791261439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144292679813865672214960070833743574928704791261439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G037082F02AtanDown ^ 2)) * q11EdgeS005G037082F02AtanH4)) = q11EdgeS005G037082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082F02AtanDown ^ 2) 3 2 q11EdgeS005G037082F02AtanH4 q11EdgeS005G037082F02AtanH3 q11EdgeS005G037082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f7954052c134a5fa : q11EdgeS005G037082F02AtanH2 = N3.frac (1221347109342524090047505655604791775129367337194964807634774675955830546213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G037082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F02AtanH2_exact : hsum (-q11EdgeS005G037082F02AtanDown ^ 2) 2 4 = q11EdgeS005G037082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G037082F02AtanDown = N3.frac (65316147793) (1099511627776) := by simp only [q11EdgeS005G037082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65316147793 : Int) * (65316147793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4266199162517018770849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanDown) = N3.frac (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F02AtanDown ^ 2) = (q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanDown) := pow_two q11EdgeS005G037082F02AtanDown
  have hBridge8 : (q11EdgeS005G037082F02AtanDown ^ 2) = N3.frac (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F02AtanDown ^ 2)) = N3.frac (-4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F02AtanH2 = N3.frac (1221347109342524090047505655604791775129367337194964807634774675955830546213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f7954052c134a5fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082F02AtanH3 = N3.frac (144292679813865672214960070833743574928704791261439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_faaf01a2112effa2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4266199162517018770849 : Int) * (144292679813865672214960070833743574928704791261439 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-615581309779250070743902482010151267815800667967826068699684307990991711 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082F02AtanDown ^ 2)) * q11EdgeS005G037082F02AtanH3) = N3.frac (-615581309779250070743902482010151267815800667967826068699684307990991711) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-615581309779250070743902482010151267815800667967826068699684307990991711 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221347109342524090047505655604791775129367337194964807634774675955830546213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G037082F02AtanDown ^ 2)) * q11EdgeS005G037082F02AtanH3)) = N3.frac (1221347109342524090047505655604791775129367337194964807634774675955830546213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221347109342524090047505655604791775129367337194964807634774675955830546213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221347109342524090047505655604791775129367337194964807634774675955830546213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G037082F02AtanDown ^ 2)) * q11EdgeS005G037082F02AtanH3)) = q11EdgeS005G037082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082F02AtanDown ^ 2) 2 3 q11EdgeS005G037082F02AtanH3 q11EdgeS005G037082F02AtanH2 q11EdgeS005G037082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_79ab7017a436ac6f : q11EdgeS005G037082F02AtanH1 = N3.frac (2461854516473631487141072338448137735523803158595110648687242541285727054517500176619797236860000443) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G037082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F02AtanH1_exact : hsum (-q11EdgeS005G037082F02AtanDown ^ 2) 1 5 = q11EdgeS005G037082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G037082F02AtanDown = N3.frac (65316147793) (1099511627776) := by simp only [q11EdgeS005G037082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65316147793 : Int) * (65316147793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4266199162517018770849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanDown) = N3.frac (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F02AtanDown ^ 2) = (q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanDown) := pow_two q11EdgeS005G037082F02AtanDown
  have hBridge8 : (q11EdgeS005G037082F02AtanDown ^ 2) = N3.frac (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F02AtanDown ^ 2)) = N3.frac (-4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F02AtanH1 = N3.frac (2461854516473631487141072338448137735523803158595110648687242541285727054517500176619797236860000443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_79ab7017a436ac6f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082F02AtanH2 = N3.frac (1221347109342524090047505655604791775129367337194964807634774675955830546213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f7954052c134a5fa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4266199162517018770849 : Int) * (1221347109342524090047505655604791775129367337194964807634774675955830546213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-5210510015019658025177732177694956842320564726823300601590515748936728759139658656723973551744837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082F02AtanDown ^ 2)) * q11EdgeS005G037082F02AtanH2) = N3.frac (-5210510015019658025177732177694956842320564726823300601590515748936728759139658656723973551744837) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-5210510015019658025177732177694956842320564726823300601590515748936728759139658656723973551744837 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461854516473631487141072338448137735523803158595110648687242541285727054517500176619797236860000443 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G037082F02AtanDown ^ 2)) * q11EdgeS005G037082F02AtanH2)) = N3.frac (2461854516473631487141072338448137735523803158595110648687242541285727054517500176619797236860000443) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461854516473631487141072338448137735523803158595110648687242541285727054517500176619797236860000443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461854516473631487141072338448137735523803158595110648687242541285727054517500176619797236860000443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G037082F02AtanDown ^ 2)) * q11EdgeS005G037082F02AtanH2)) = q11EdgeS005G037082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082F02AtanDown ^ 2) 1 4 q11EdgeS005G037082F02AtanH2 q11EdgeS005G037082F02AtanH1 q11EdgeS005G037082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_730560bb579df212 : q11EdgeS005G037082F02AtanH0 = N3.frac (8936993065894719716316105618230966257795190095190854486859269211966374661931688762086056974997099428549157298174236609061733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G037082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F02AtanH0_exact : hsum (-q11EdgeS005G037082F02AtanDown ^ 2) 0 6 = q11EdgeS005G037082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G037082F02AtanDown = N3.frac (65316147793) (1099511627776) := by simp only [q11EdgeS005G037082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65316147793 : Int) * (65316147793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4266199162517018770849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanDown) = N3.frac (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F02AtanDown ^ 2) = (q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanDown) := pow_two q11EdgeS005G037082F02AtanDown
  have hBridge8 : (q11EdgeS005G037082F02AtanDown ^ 2) = N3.frac (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F02AtanDown ^ 2)) = N3.frac (-4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F02AtanH0 = N3.frac (8936993065894719716316105618230966257795190095190854486859269211966374661931688762086056974997099428549157298174236609061733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_730560bb579df212
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082F02AtanH1 = N3.frac (2461854516473631487141072338448137735523803158595110648687242541285727054517500176619797236860000443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_79ab7017a436ac6f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4266199162517018770849 : Int) * (2461854516473631487141072338448137735523803158595110648687242541285727054517500176619797236860000443 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-10502761676418546841654312759469886757240476962404985098965458446969348356665977305664174118578157376247192711333455486107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082F02AtanDown ^ 2)) * q11EdgeS005G037082F02AtanH1) = N3.frac (-10502761676418546841654312759469886757240476962404985098965458446969348356665977305664174118578157376247192711333455486107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-10502761676418546841654312759469886757240476962404985098965458446969348356665977305664174118578157376247192711333455486107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8936993065894719716316105618230966257795190095190854486859269211966374661931688762086056974997099428549157298174236609061733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G037082F02AtanDown ^ 2)) * q11EdgeS005G037082F02AtanH1)) = N3.frac (8936993065894719716316105618230966257795190095190854486859269211966374661931688762086056974997099428549157298174236609061733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8936993065894719716316105618230966257795190095190854486859269211966374661931688762086056974997099428549157298174236609061733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8936993065894719716316105618230966257795190095190854486859269211966374661931688762086056974997099428549157298174236609061733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G037082F02AtanDown ^ 2)) * q11EdgeS005G037082F02AtanH1)) = q11EdgeS005G037082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082F02AtanDown ^ 2) 0 5 q11EdgeS005G037082F02AtanH1 q11EdgeS005G037082F02AtanH0 q11EdgeS005G037082F02AtanH1_exact hBridge33
theorem q11EdgeS005G037082F02AtanP0_exact : (q11EdgeS005G037082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G037082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G037082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G037082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_640f453990b8ae9d : q11EdgeS005G037082F02AtanP1 = N3.frac (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G037082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F02AtanP1_exact : (q11EdgeS005G037082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G037082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G037082F02AtanP1 = N3.frac (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_640f453990b8ae9d
  have hBridge2 : q11EdgeS005G037082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F02AtanDown = N3.frac (65316147793) (1099511627776) := by simp only [q11EdgeS005G037082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65316147793 : Int) * (65316147793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4266199162517018770849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanDown) = N3.frac (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F02AtanDown ^ 2) = (q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanDown) := pow_two q11EdgeS005G037082F02AtanDown
  have hBridge10 : (q11EdgeS005G037082F02AtanDown ^ 2) = N3.frac (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4266199162517018770849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4266199162517018770849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082F02AtanP0 * (q11EdgeS005G037082F02AtanDown ^ 2)) = N3.frac (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4266199162517018770849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4266199162517018770849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082F02AtanP0 * (q11EdgeS005G037082F02AtanDown ^ 2)) = q11EdgeS005G037082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F02AtanDown ^ 2) 0 q11EdgeS005G037082F02AtanP0 q11EdgeS005G037082F02AtanP1 q11EdgeS005G037082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ae5fc48ee214639a : q11EdgeS005G037082F02AtanP2 = N3.frac (18200455294260912338135856066486210772180801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G037082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F02AtanP2_exact : (q11EdgeS005G037082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G037082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G037082F02AtanP2 = N3.frac (18200455294260912338135856066486210772180801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ae5fc48ee214639a
  have hBridge2 : q11EdgeS005G037082F02AtanP1 = N3.frac (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_640f453990b8ae9d
  have hBridge3 : q11EdgeS005G037082F02AtanDown = N3.frac (65316147793) (1099511627776) := by simp only [q11EdgeS005G037082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65316147793 : Int) * (65316147793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4266199162517018770849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanDown) = N3.frac (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F02AtanDown ^ 2) = (q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanDown) := pow_two q11EdgeS005G037082F02AtanDown
  have hBridge10 : (q11EdgeS005G037082F02AtanDown ^ 2) = N3.frac (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4266199162517018770849 : Int) * (4266199162517018770849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (18200455294260912338135856066486210772180801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082F02AtanP1 * (q11EdgeS005G037082F02AtanDown ^ 2)) = N3.frac (18200455294260912338135856066486210772180801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18200455294260912338135856066486210772180801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (18200455294260912338135856066486210772180801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082F02AtanP1 * (q11EdgeS005G037082F02AtanDown ^ 2)) = q11EdgeS005G037082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F02AtanDown ^ 2) 1 q11EdgeS005G037082F02AtanP1 q11EdgeS005G037082F02AtanP2 q11EdgeS005G037082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_06d5d3eb4a785e51 : q11EdgeS005G037082F02AtanP3 = N3.frac (77646767133804344651441601293964427652302186854529222896216270049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G037082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F02AtanP3_exact : (q11EdgeS005G037082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G037082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G037082F02AtanP3 = N3.frac (77646767133804344651441601293964427652302186854529222896216270049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_06d5d3eb4a785e51
  have hBridge2 : q11EdgeS005G037082F02AtanP2 = N3.frac (18200455294260912338135856066486210772180801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ae5fc48ee214639a
  have hBridge3 : q11EdgeS005G037082F02AtanDown = N3.frac (65316147793) (1099511627776) := by simp only [q11EdgeS005G037082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65316147793 : Int) * (65316147793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4266199162517018770849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanDown) = N3.frac (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F02AtanDown ^ 2) = (q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanDown) := pow_two q11EdgeS005G037082F02AtanDown
  have hBridge10 : (q11EdgeS005G037082F02AtanDown ^ 2) = N3.frac (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18200455294260912338135856066486210772180801 : Int) * (4266199162517018770849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (77646767133804344651441601293964427652302186854529222896216270049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082F02AtanP2 * (q11EdgeS005G037082F02AtanDown ^ 2)) = N3.frac (77646767133804344651441601293964427652302186854529222896216270049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77646767133804344651441601293964427652302186854529222896216270049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (77646767133804344651441601293964427652302186854529222896216270049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082F02AtanP2 * (q11EdgeS005G037082F02AtanDown ^ 2)) = q11EdgeS005G037082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F02AtanDown ^ 2) 2 q11EdgeS005G037082F02AtanP2 q11EdgeS005G037082F02AtanP3 q11EdgeS005G037082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f424d61e3e6a71e7 : q11EdgeS005G037082F02AtanP4 = N3.frac (331256572918390073127857394521193460944971033236683050016992488644162382771609433001601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G037082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F02AtanP4_exact : (q11EdgeS005G037082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G037082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G037082F02AtanP4 = N3.frac (331256572918390073127857394521193460944971033236683050016992488644162382771609433001601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f424d61e3e6a71e7
  have hBridge2 : q11EdgeS005G037082F02AtanP3 = N3.frac (77646767133804344651441601293964427652302186854529222896216270049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_06d5d3eb4a785e51
  have hBridge3 : q11EdgeS005G037082F02AtanDown = N3.frac (65316147793) (1099511627776) := by simp only [q11EdgeS005G037082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65316147793 : Int) * (65316147793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4266199162517018770849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanDown) = N3.frac (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F02AtanDown ^ 2) = (q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanDown) := pow_two q11EdgeS005G037082F02AtanDown
  have hBridge10 : (q11EdgeS005G037082F02AtanDown ^ 2) = N3.frac (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (77646767133804344651441601293964427652302186854529222896216270049 : Int) * (4266199162517018770849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (331256572918390073127857394521193460944971033236683050016992488644162382771609433001601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082F02AtanP3 * (q11EdgeS005G037082F02AtanDown ^ 2)) = N3.frac (331256572918390073127857394521193460944971033236683050016992488644162382771609433001601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (331256572918390073127857394521193460944971033236683050016992488644162382771609433001601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (331256572918390073127857394521193460944971033236683050016992488644162382771609433001601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082F02AtanP3 * (q11EdgeS005G037082F02AtanDown ^ 2)) = q11EdgeS005G037082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F02AtanDown ^ 2) 3 q11EdgeS005G037082F02AtanP3 q11EdgeS005G037082F02AtanP4 q11EdgeS005G037082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_93d3702d153ace38 : q11EdgeS005G037082F02AtanP5 = N3.frac (1413206513962693490533102111758306989259618260166916585274036837431597918614633826142465893802343565669129249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G037082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F02AtanP5_exact : (q11EdgeS005G037082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G037082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G037082F02AtanP5 = N3.frac (1413206513962693490533102111758306989259618260166916585274036837431597918614633826142465893802343565669129249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_93d3702d153ace38
  have hBridge2 : q11EdgeS005G037082F02AtanP4 = N3.frac (331256572918390073127857394521193460944971033236683050016992488644162382771609433001601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f424d61e3e6a71e7
  have hBridge3 : q11EdgeS005G037082F02AtanDown = N3.frac (65316147793) (1099511627776) := by simp only [q11EdgeS005G037082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65316147793 : Int) * (65316147793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4266199162517018770849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanDown) = N3.frac (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F02AtanDown ^ 2) = (q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanDown) := pow_two q11EdgeS005G037082F02AtanDown
  have hBridge10 : (q11EdgeS005G037082F02AtanDown ^ 2) = N3.frac (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (331256572918390073127857394521193460944971033236683050016992488644162382771609433001601 : Int) * (4266199162517018770849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1413206513962693490533102111758306989259618260166916585274036837431597918614633826142465893802343565669129249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082F02AtanP4 * (q11EdgeS005G037082F02AtanDown ^ 2)) = N3.frac (1413206513962693490533102111758306989259618260166916585274036837431597918614633826142465893802343565669129249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1413206513962693490533102111758306989259618260166916585274036837431597918614633826142465893802343565669129249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1413206513962693490533102111758306989259618260166916585274036837431597918614633826142465893802343565669129249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082F02AtanP4 * (q11EdgeS005G037082F02AtanDown ^ 2)) = q11EdgeS005G037082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F02AtanDown ^ 2) 4 q11EdgeS005G037082F02AtanP4 q11EdgeS005G037082F02AtanP5 q11EdgeS005G037082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b56d71d797327a29 : q11EdgeS005G037082F02AtanP6 = N3.frac (6029020446331238563379967107160477495686412531716211193642452606700508092235927020021966406449534793069323008631346456542094462401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G037082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F02AtanP6_exact : (q11EdgeS005G037082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G037082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G037082F02AtanP6 = N3.frac (6029020446331238563379967107160477495686412531716211193642452606700508092235927020021966406449534793069323008631346456542094462401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b56d71d797327a29
  have hBridge2 : q11EdgeS005G037082F02AtanP5 = N3.frac (1413206513962693490533102111758306989259618260166916585274036837431597918614633826142465893802343565669129249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_93d3702d153ace38
  have hBridge3 : q11EdgeS005G037082F02AtanDown = N3.frac (65316147793) (1099511627776) := by simp only [q11EdgeS005G037082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65316147793 : Int) * (65316147793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4266199162517018770849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanDown) = N3.frac (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F02AtanDown ^ 2) = (q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanDown) := pow_two q11EdgeS005G037082F02AtanDown
  have hBridge10 : (q11EdgeS005G037082F02AtanDown ^ 2) = N3.frac (4266199162517018770849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1413206513962693490533102111758306989259618260166916585274036837431597918614633826142465893802343565669129249 : Int) * (4266199162517018770849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6029020446331238563379967107160477495686412531716211193642452606700508092235927020021966406449534793069323008631346456542094462401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082F02AtanP5 * (q11EdgeS005G037082F02AtanDown ^ 2)) = N3.frac (6029020446331238563379967107160477495686412531716211193642452606700508092235927020021966406449534793069323008631346456542094462401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6029020446331238563379967107160477495686412531716211193642452606700508092235927020021966406449534793069323008631346456542094462401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6029020446331238563379967107160477495686412531716211193642452606700508092235927020021966406449534793069323008631346456542094462401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082F02AtanP5 * (q11EdgeS005G037082F02AtanDown ^ 2)) = q11EdgeS005G037082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F02AtanDown ^ 2) 5 q11EdgeS005G037082F02AtanP5 q11EdgeS005G037082F02AtanP6 q11EdgeS005G037082F02AtanP5_exact hBridge19
def q11EdgeS005G037082F02AtanSeries : QI := ⟨((705686220226268558126135038379583592581564889343849047129019568745270256418544582529617225841646851140505386784866396457421834758555535043853624105718723318979 : Rat) / (3465 * 2 ^ 520)), ((705686220237085626774615820750453002719399692465025445044152883133413949714649484501706658320963365197590957023607194901927195069015021515408117200277448223549 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS005G037082F02AtanShifted : QI := ⟨((705686220226268558126135038379583592581564889343849047129019568745270256418544582529617225841646851140505386784866396457421834758555535043853624105718723318979 : Rat) / (3465 * 2 ^ 520)), ((705686220237085626774615820750453002719399692465025445044152883133413949714649484501706658320963365197590957023607194901927195069015021515408117200277448223549 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS005G037082F02AtanPositive : QI := ⟨((342868918579600153908895859130815346774145527503629108484801373010776638184141502237077902785053322201004400918914141331478928144017505846809514741837244194904989729559307639 : Rat) / (66089630126953125 * 2 ^ 520)), ((342868918579806473121007276750553941149638873122701430694345169505749536217378662761203654286241575786983810005636909133278629636477531432066111541985374045895216904701057673 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS005G037082F02AtanValue : QI := ⟨((1661869347873 : Rat) / 1099511627776), ((1661869347875 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_377a26033feed8bc : q11EdgeS005G037082F02AtanSeries.lo = N3.frac (705686220226268558126135038379583592581564889343849047129019568745270256418544582529617225841646851140505386784866396457421834758555535043853624105718723318979) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0674b212650c5429 : q11EdgeS005G037082F02AtanSeries.hi = N3.frac (705686220237085626774615820750453002719399692465025445044152883133413949714649484501706658320963365197590957023607194901927195069015021515408117200277448223549) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F02AtanSeries_exact : atser q11EdgeS005G037082F02AtanRatio = q11EdgeS005G037082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G037082F02AtanRatio q11EdgeS005G037082F02AtanDown q11EdgeS005G037082F02AtanUp q11EdgeS005G037082F02AtanH0 q11EdgeS005G037082F02AtanP6 q11EdgeS005G037082F02AtanSeries
    q11EdgeS005G037082F02AtanDown_exact q11EdgeS005G037082F02AtanUp_exact q11EdgeS005G037082F02AtanH0_exact q11EdgeS005G037082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082F02AtanDown = N3.frac (65316147793) (1099511627776) := by simp only [q11EdgeS005G037082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082F02AtanUp = N3.frac (32658073897) (549755813888) := by simp only [q11EdgeS005G037082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G037082F02AtanH0 = N3.frac (8936993065894719716316105618230966257795190095190854486859269211966374661931688762086056974997099428549157298174236609061733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_730560bb579df212
  have hBridge7 : q11EdgeS005G037082F02AtanP6 = N3.frac (6029020446331238563379967107160477495686412531716211193642452606700508092235927020021966406449534793069323008631346456542094462401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b56d71d797327a29
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (65316147793 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G037082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (65316147793 : Int) * (8936993065894719716316105618230966257795190095190854486859269211966374661931688762086056974997099428549157298174236609061733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (583729959916995700769213788066571427303346774582015590205657204240770371565140594054490112363529052021432601653153007422427315688705269 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanH0) = N3.frac (583729959916995700769213788066571427303346774582015590205657204240770371565140594054490112363529052021432601653153007422427315688705269) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (65316147793 : Int) * (6029020446331238563379967107160477495686412531716211193642452606700508092235927020021966406449534793069323008631346456542094462401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (393792390519590002638466929186772416676704240903543350257951376458248488640674285064116827910138922940211573726220439808090293631950597630993 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanP6) = N3.frac (393792390519590002638466929186772416676704240903543350257951376458248488640674285064116827910138922940211573726220439808090293631950597630993) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (393792390519590002638466929186772416676704240903543350257951376458248488640674285064116827910138922940211573726220439808090293631950597630993 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (30291722347660769433728225322059416667438787761811026942919336650634499126205714235701294454626070995400890286632341523699253356303892125461 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanP6) / (13 : Rat)) = N3.frac (30291722347660769433728225322059416667438787761811026942919336650634499126205714235701294454626070995400890286632341523699253356303892125461) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((583729959916995700769213788066571427303346774582015590205657204240770371565140594054490112363529052021432601653153007422427315688705269 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (30291722347660769433728225322059416667438787761811026942919336650634499126205714235701294454626070995400890286632341523699253356303892125461 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (705686220226268558126135038379583592581564889343849047129019568745270256418544582529617225841646851140505386784866396457421834758555535043853624105718723318979 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanH0) - ((q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanP6) / (13 : Rat))) = N3.frac (705686220226268558126135038379583592581564889343849047129019568745270256418544582529617225841646851140505386784866396457421834758555535043853624105718723318979) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((583729959916995700769213788066571427303346774582015590205657204240770371565140594054490112363529052021432601653153007422427315688705269 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (30291722347660769433728225322059416667438787761811026942919336650634499126205714235701294454626070995400890286632341523699253356303892125461 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (705686220226268768047770907668715768318166371215606552479818758095686970849547571426696170447246504550475957343538394585591521120682294279679383291691152763709 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanH0) + ((q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanP6) / (13 : Rat))) = N3.frac (705686220226268768047770907668715768318166371215606552479818758095686970849547571426696170447246504550475957343538394585591521120682294279679383291691152763709) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((32658073897 : Int) * 1099511627776 - (65316147793 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G037082F02AtanUp - q11EdgeS005G037082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((705686220226268768047770907668715768318166371215606552479818758095686970849547571426696170447246504550475957343538394585591521120682294279679383291691152763709 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (705686220237085626774615820750453002719399692465025445044152883133413949714649484501706658320963365197590957023607194901927195069015021515408117200277448223549 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanH0) + ((q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G037082F02AtanUp - q11EdgeS005G037082F02AtanDown)) = N3.frac (705686220237085626774615820750453002719399692465025445044152883133413949714649484501706658320963365197590957023607194901927195069015021515408117200277448223549) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G037082F02AtanSeries.lo = N3.frac (705686220226268558126135038379583592581564889343849047129019568745270256418544582529617225841646851140505386784866396457421834758555535043853624105718723318979) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_377a26033feed8bc
  have hBridge52 : q11EdgeS005G037082F02AtanSeries.hi = N3.frac (705686220237085626774615820750453002719399692465025445044152883133413949714649484501706658320963365197590957023607194901927195069015021515408117200277448223549) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0674b212650c5429
  have hInt53 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (705686220226268558126135038379583592581564889343849047129019568745270256418544582529617225841646851140505386784866396457421834758555535043853624105718723318979 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (705686220226268558126135038379583592581564889343849047129019568745270256418544582529617225841646851140505386784866396457421834758555535043853624105718723318979 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanH0) - ((q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanP6) / (13 : Rat))) = q11EdgeS005G037082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (705686220237085626774615820750453002719399692465025445044152883133413949714649484501706658320963365197590957023607194901927195069015021515408117200277448223549 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (705686220237085626774615820750453002719399692465025445044152883133413949714649484501706658320963365197590957023607194901927195069015021515408117200277448223549 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanH0) + ((q11EdgeS005G037082F02AtanDown * q11EdgeS005G037082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G037082F02AtanUp - q11EdgeS005G037082F02AtanDown)) = q11EdgeS005G037082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5f49e01f9f134063 : q11EdgeS005G037082F02AtanShifted.lo = N3.frac (705686220226268558126135038379583592581564889343849047129019568745270256418544582529617225841646851140505386784866396457421834758555535043853624105718723318979) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6aab3337dd3f43cf : q11EdgeS005G037082F02AtanShifted.hi = N3.frac (705686220237085626774615820750453002719399692465025445044152883133413949714649484501706658320963365197590957023607194901927195069015021515408117200277448223549) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F02AtanShifted_exact : atanS q11EdgeS005G037082F02AtanReduced = q11EdgeS005G037082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G037082F02AtanReduced q11EdgeS005G037082F02AtanRatio q11EdgeS005G037082F02AtanIndex q11EdgeS005G037082F02AtanSeries q11EdgeS005G037082F02AtanShifted
    q11EdgeS005G037082F02AtanIndex_exact q11EdgeS005G037082F02AtanRatio_exact q11EdgeS005G037082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082F02AtanSeries.lo = N3.frac (705686220226268558126135038379583592581564889343849047129019568745270256418544582529617225841646851140505386784866396457421834758555535043853624105718723318979) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_377a26033feed8bc
  have hBridge5 : q11EdgeS005G037082F02AtanSeries.hi = N3.frac (705686220237085626774615820750453002719399692465025445044152883133413949714649484501706658320963365197590957023607194901927195069015021515408117200277448223549) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0674b212650c5429
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (705686220226268558126135038379583592581564889343849047129019568745270256418544582529617225841646851140505386784866396457421834758555535043853624105718723318979 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (705686220226268558126135038379583592581564889343849047129019568745270256418544582529617225841646851140505386784866396457421834758555535043853624105718723318979 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G037082F02AtanSeries.lo) = N3.frac (705686220226268558126135038379583592581564889343849047129019568745270256418544582529617225841646851140505386784866396457421834758555535043853624105718723318979) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (705686220237085626774615820750453002719399692465025445044152883133413949714649484501706658320963365197590957023607194901927195069015021515408117200277448223549 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (705686220237085626774615820750453002719399692465025445044152883133413949714649484501706658320963365197590957023607194901927195069015021515408117200277448223549 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G037082F02AtanSeries.hi) = N3.frac (705686220237085626774615820750453002719399692465025445044152883133413949714649484501706658320963365197590957023607194901927195069015021515408117200277448223549) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G037082F02AtanShifted.lo = N3.frac (705686220226268558126135038379583592581564889343849047129019568745270256418544582529617225841646851140505386784866396457421834758555535043853624105718723318979) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f49e01f9f134063
  have hBridge17 : q11EdgeS005G037082F02AtanShifted.hi = N3.frac (705686220237085626774615820750453002719399692465025445044152883133413949714649484501706658320963365197590957023607194901927195069015021515408117200277448223549) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6aab3337dd3f43cf
  have hInt18 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (705686220226268558126135038379583592581564889343849047129019568745270256418544582529617225841646851140505386784866396457421834758555535043853624105718723318979 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (705686220226268558126135038379583592581564889343849047129019568745270256418544582529617225841646851140505386784866396457421834758555535043853624105718723318979 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G037082F02AtanSeries.lo) = q11EdgeS005G037082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (705686220237085626774615820750453002719399692465025445044152883133413949714649484501706658320963365197590957023607194901927195069015021515408117200277448223549 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (705686220237085626774615820750453002719399692465025445044152883133413949714649484501706658320963365197590957023607194901927195069015021515408117200277448223549 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G037082F02AtanSeries.hi) = q11EdgeS005G037082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G037082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8510572c6927eaed : q11EdgeS005G037082F02AtanPositive.lo = N3.frac (342868918579600153908895859130815346774145527503629108484801373010776638184141502237077902785053322201004400918914141331478928144017505846809514741837244194904989729559307639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d1cb87dc53a22621 : q11EdgeS005G037082F02AtanPositive.hi = N3.frac (342868918579806473121007276750553941149638873122701430694345169505749536217378662761203654286241575786983810005636909133278629636477531432066111541985374045895216904701057673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F02AtanPositive_exact : atanP q11EdgeS005G037082F02AtanMagnitude = q11EdgeS005G037082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G037082F02AtanMagnitude q11EdgeS005G037082F02AtanReduced q11EdgeS005G037082F02AtanShifted q11EdgeS005G037082F02AtanPositive
    q11EdgeS005G037082F02AtanReduced_exact q11EdgeS005G037082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082F02AtanMagnitude = N3.frac (1960827293461396622149) (116482338213750000000) := by simp only [q11EdgeS005G037082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (116482338213750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 116482338213750000000 < (1960827293461396622149 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G037082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G037082F02AtanShifted.lo = N3.frac (705686220226268558126135038379583592581564889343849047129019568745270256418544582529617225841646851140505386784866396457421834758555535043853624105718723318979) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f49e01f9f134063
  have hBridge24 : q11EdgeS005G037082F02AtanShifted.hi = N3.frac (705686220237085626774615820750453002719399692465025445044152883133413949714649484501706658320963365197590957023607194901927195069015021515408117200277448223549) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6aab3337dd3f43cf
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (705686220237085626774615820750453002719399692465025445044152883133413949714649484501706658320963365197590957023607194901927195069015021515408117200277448223549 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (342868918579600153908895859130815346774145527503629108484801373010776638184141502237077902785053322201004400918914141331478928144017505846809514741837244194904989729559307639 : Int) * 100000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G037082F02AtanShifted.hi) = N3.frac (342868918579600153908895859130815346774145527503629108484801373010776638184141502237077902785053322201004400918914141331478928144017505846809514741837244194904989729559307639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (705686220226268558126135038379583592581564889343849047129019568745270256418544582529617225841646851140505386784866396457421834758555535043853624105718723318979 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (342868918579806473121007276750553941149638873122701430694345169505749536217378662761203654286241575786983810005636909133278629636477531432066111541985374045895216904701057673 : Int) * 200000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G037082F02AtanShifted.lo) = N3.frac (342868918579806473121007276750553941149638873122701430694345169505749536217378662761203654286241575786983810005636909133278629636477531432066111541985374045895216904701057673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G037082F02AtanPositive.lo = N3.frac (342868918579600153908895859130815346774145527503629108484801373010776638184141502237077902785053322201004400918914141331478928144017505846809514741837244194904989729559307639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8510572c6927eaed
  have hBridge46 : q11EdgeS005G037082F02AtanPositive.hi = N3.frac (342868918579806473121007276750553941149638873122701430694345169505749536217378662761203654286241575786983810005636909133278629636477531432066111541985374045895216904701057673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1cb87dc53a22621
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (342868918579600153908895859130815346774145527503629108484801373010776638184141502237077902785053322201004400918914141331478928144017505846809514741837244194904989729559307639 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (342868918579600153908895859130815346774145527503629108484801373010776638184141502237077902785053322201004400918914141331478928144017505846809514741837244194904989729559307639 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G037082F02AtanShifted.hi) = q11EdgeS005G037082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (342868918579806473121007276750553941149638873122701430694345169505749536217378662761203654286241575786983810005636909133278629636477531432066111541985374045895216904701057673 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (342868918579806473121007276750553941149638873122701430694345169505749536217378662761203654286241575786983810005636909133278629636477531432066111541985374045895216904701057673 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G037082F02AtanShifted.lo) = q11EdgeS005G037082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G037082F02AtanValue_exact : atanI q11EdgeS005G037082F02AtanArgument = q11EdgeS005G037082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G037082F02AtanArgument q11EdgeS005G037082F02AtanMagnitude q11EdgeS005G037082F02AtanPositive q11EdgeS005G037082F02AtanValue
    q11EdgeS005G037082F02AtanMagnitude_exact q11EdgeS005G037082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082F02AtanArgument = N3.frac (1960827293461396622149) (116482338213750000000) := by simp only [q11EdgeS005G037082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (116482338213750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 116482338213750000000 ≤ (1960827293461396622149 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G037082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G037082F02AtanPositive.lo = N3.frac (342868918579600153908895859130815346774145527503629108484801373010776638184141502237077902785053322201004400918914141331478928144017505846809514741837244194904989729559307639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8510572c6927eaed
  have hBridge10 : q11EdgeS005G037082F02AtanPositive.hi = N3.frac (342868918579806473121007276750553941149638873122701430694345169505749536217378662761203654286241575786983810005636909133278629636477531432066111541985374045895216904701057673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1cb87dc53a22621
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1661869347873 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (342868918579600153908895859130815346774145527503629108484801373010776638184141502237077902785053322201004400918914141331478928144017505846809514741837244194904989729559307639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 210046703206551810264907199548122019376004658638688596358044862409476714694366866097985486522495111850217377537519434081879593078383293133174551882282576812316365288441380864 rfl
  have hInt13 : (342868918579600153908895859130815346774145527503629108484801373010776638184141502237077902785053322201004400918914141331478928144017505846809514741837244194904989729559307639 : Int) * 1099511627776 < ((1661869347873 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16799265920650821327006846442030601872608635152095793553147229399585357396477080555425130875690046240339069672520478839059162800246564605421115079661179987683634711558619135 rfl
  have hBridge14 : (rdn q11EdgeS005G037082F02AtanPositive.lo) = N3.frac (1661869347873) 1099511627776 := root129_rdn_cert (1661869347873 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1661869347875 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (342868918579806473121007276750553941149638873122701430694345169505749536217378662761203654286241575786983810005636909133278629636477531432066111541985374045895216904701057673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 210051106829435779626702442966856002809758788531760852997387288129073961137237271835347167655199209920816905324350651446560159055841249767562095304819826820452188709084725247 rfl
  have hInt17 : (342868918579806473121007276750553941149638873122701430694345169505749536217378662761203654286241575786983810005636909133278629636477531432066111541985374045895216904701057673 : Int) * 1099511627776 ≤ (1661869347875 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16794862297766851965211603023296618438854505259023536913804803679988110953606674818063449742985948169739541885689261474378596822788607971033571657123929979547811290915274752 rfl
  have hBridge18 : (rup q11EdgeS005G037082F02AtanPositive.hi) = N3.frac (1661869347875) 1099511627776 := root129_rup_cert (1661869347875 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G037082F02AtanValue.lo = N3.frac (1661869347873) (1099511627776) := by simp only [q11EdgeS005G037082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G037082F02AtanValue.hi = N3.frac (1661869347875) (1099511627776) := by simp only [q11EdgeS005G037082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1661869347873 : Int) * 1099511627776 = (1661869347873 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G037082F02AtanPositive.lo) = q11EdgeS005G037082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1661869347875 : Int) * 1099511627776 = (1661869347875 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G037082F02AtanPositive.hi) = q11EdgeS005G037082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G037082F02 : EV := ⟨⟨((-129807976333 : Rat) / 1099511627776), ((-129807975389 : Rat) / 1099511627776)⟩, ⟨((945771739201 : Rat) / 1099511627776), ((1891543479201 : Rat) / 2199023255552)⟩, ⟨((1661869347873 : Rat) / 1099511627776), ((1661869347875 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G037082F02AtU_exact : edge q11EdgeS005G037082F02U q11EdgeS005G037082Y = q11EdgeS005G037082F02 := by
  refine q11Edge082_exact q11EdgeS005G037082F02U q11EdgeS005G037082Y q11EdgeS005G037082F02LogArgument q11EdgeS005G037082F02AtanArgument q11EdgeS005G037082F02LogValue q11EdgeS005G037082F02AtanValue q11EdgeS005G037082F02
    q11EdgeS005G037082F02LogArgument_exact q11EdgeS005G037082F02AtanArgument_exact q11EdgeS005G037082F02LogValue_exact q11EdgeS005G037082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082F02U = N3.frac (1960827293461396622149) (831065587905948005000) := by simp only [q11EdgeS005G037082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082Y = N3.frac (23296467642750000) (166213117581189601) := by simp only [q11EdgeS005G037082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (831065587905948005000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 831065587905948005000 ≤ (1960827293461396622149 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G037082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (166213117581189601 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 166213117581189601 ≤ (23296467642750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G037082F02LogValue.lo = N3.frac (945771739201) (549755813888) := by simp only [q11EdgeS005G037082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G037082F02LogValue.hi = N3.frac (1891543479201) (1099511627776) := by simp only [q11EdgeS005G037082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (945771739201 : Int) * (1099511627776 : Int) = (945771739201 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F02LogValue.lo) = N3.frac (945771739201) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1891543479201 : Int) * (2199023255552 : Int) = (1891543479201 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F02LogValue.hi) = N3.frac (1891543479201) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G037082F02AtanValue.lo = N3.frac (1661869347873) (1099511627776) := by simp only [q11EdgeS005G037082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G037082F02AtanValue.hi = N3.frac (1661869347875) (1099511627776) := by simp only [q11EdgeS005G037082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((945771739201 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-153739888575 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F02LogValue.lo) - (1 : Rat)) = N3.frac (-153739888575) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2811588545683345569753753190400 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1960827293461396622149 : Int) * (-153739888575 : Int) * (2811588545683345569753753190400 : Int) = (-927561137266381362317134267839 : Int) * 831065587905948005000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F02LogValue.lo) - (1 : Rat))) = N3.frac (-927561137266381362317134267839) (2811588545683345569753753190400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (23296467642750000 : Int) * (1661869347873 : Int) * (11422078466838591377124622336 : Int) = (2419730343075086752273171875 : Int) * 166213117581189601 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G037082Y * q11EdgeS005G037082F02AtanValue.lo) = N3.frac (2419730343075086752273171875) (11422078466838591377124622336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2811588545683345569753753190400 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-927561137266381362317134267839 : Int) * 11422078466838591377124622336 + (2419730343075086752273171875 : Int) * 2811588545683345569753753190400) * (36550651093883492406798791475200 : Int) = (-4315157686622680102848595481907 : Int) * 2811588545683345569753753190400 * 11422078466838591377124622336 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082F02AtanValue.lo)) = N3.frac (-4315157686622680102848595481907) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1891543479201 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-307479776351 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F02LogValue.hi) - (1 : Rat)) = N3.frac (-307479776351) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1827532554694174620339939573760000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1960827293461396622149 : Int) * (-307479776351 : Int) * (1827532554694174620339939573760000 : Int) = (-602914737656446878030481372998299 : Int) * 831065587905948005000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F02LogValue.hi) - (1 : Rat))) = N3.frac (-602914737656446878030481372998299) (1827532554694174620339939573760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (23296467642750000 : Int) * (1661869347875 : Int) * (11422078466838591377124622336 : Int) = (2419730343077998810728515625 : Int) * 166213117581189601 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G037082Y * q11EdgeS005G037082F02AtanValue.hi) = N3.frac (2419730343077998810728515625) (11422078466838591377124622336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1827532554694174620339939573760000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1827532554694174620339939573760000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-602914737656446878030481372998299 : Int) * 11422078466838591377124622336 + (2419730343077998810728515625 : Int) * 1827532554694174620339939573760000) * (1827532554694174620339939573760000 : Int) = (-215757882763967068313918872998299 : Int) * 1827532554694174620339939573760000 * 11422078466838591377124622336 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082F02AtanValue.hi)) = N3.frac (-215757882763967068313918872998299) (1827532554694174620339939573760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (36550651093883492406798791475200 : Nat) := by decide +kernel
  have hInt79 : (-129807976333 : Int) * 36550651093883492406798791475200 ≤ (-4315157686622680102848595481907 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-4315157686622680102848595481907 : Int) * 1099511627776 < ((-129807976333 : Int)+1) * 36550651093883492406798791475200 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082F02AtanValue.lo))) = N3.frac (-129807976333) 1099511627776 := root129_rdn_cert (-129807976333 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1827532554694174620339939573760000 : Nat) := by decide +kernel
  have hInt83 : ((-129807975389 : Int)-1) * 1827532554694174620339939573760000 < (-215757882763967068313918872998299 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-215757882763967068313918872998299 : Int) * 1099511627776 ≤ (-129807975389 : Int) * 1827532554694174620339939573760000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082F02AtanValue.hi))) = N3.frac (-129807975389) 1099511627776 := root129_rup_cert (-129807975389 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G037082F02.g.lo = N3.frac (-129807976333) (1099511627776) := by simp only [q11EdgeS005G037082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-129807976333 : Int) * 1099511627776 = (-129807976333 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082F02AtanValue.lo))) = q11EdgeS005G037082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G037082F02.g.hi = N3.frac (-129807975389) (1099511627776) := by simp only [q11EdgeS005G037082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-129807975389 : Int) * 1099511627776 = (-129807975389 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082F02AtanValue.hi))) = q11EdgeS005G037082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G037082F02.l.lo = N3.frac (945771739201) (1099511627776) := by simp only [q11EdgeS005G037082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (945771739201 : Int) * 1099511627776 = (945771739201 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F02LogValue.lo) = q11EdgeS005G037082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G037082F02.l.hi = N3.frac (1891543479201) (2199023255552) := by simp only [q11EdgeS005G037082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1891543479201 : Int) * 2199023255552 = (1891543479201 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F02LogValue.hi) = q11EdgeS005G037082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G037082F02.a.lo = N3.frac (1661869347873) (1099511627776) := by simp only [q11EdgeS005G037082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1661869347873 : Int) * 1099511627776 = (1661869347873 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G037082F02AtanValue.lo = q11EdgeS005G037082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G037082F02.a.hi = N3.frac (1661869347875) (1099511627776) := by simp only [q11EdgeS005G037082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1661869347875 : Int) * 1099511627776 = (1661869347875 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G037082F02AtanValue.hi = q11EdgeS005G037082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G037082F02_exact : edge (q11EdgeS005G037082X + frequencyEdge 2) q11EdgeS005G037082Y = q11EdgeS005G037082F02 := by
  rw [q11EdgeS005G037082F02U_exact]
  exact q11EdgeS005G037082F02AtU_exact

end Li2Lean.P0.Q11Data
end
