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

def q11EdgeS005G028082F03U : Rat := ((57173787028892984642589 : Rat) / 16113808892737770805000)
def q11EdgeS005G028082F03LogArgument : Rat := ((3366276048493219380182239415642883804072622921 : Rat) / 259654837031674863180278301880710348025000000)
def q11EdgeS005G028082F03AtanArgument : Rat := ((57173787028892984642589 : Rat) / 9870872568725000000000)
theorem q11EdgeS005G028082F03U_exact : q11EdgeS005G028082X + frequencyEdge 3 = q11EdgeS005G028082F03U := by
  have hBridge1 : q11EdgeS005G028082X = N3.frac (775455904310786825089) (16113808892737770805000) := by simp only [q11EdgeS005G028082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((775455904310786825089 : Int) * 2 + (7 : Int) * 16113808892737770805000) * (16113808892737770805000 : Int) = (57173787028892984642589 : Int) * 16113808892737770805000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G028082X + frequencyEdge 3) = N3.frac (57173787028892984642589) (16113808892737770805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G028082F03U = N3.frac (57173787028892984642589) (16113808892737770805000) := by simp only [q11EdgeS005G028082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (57173787028892984642589 : Int) * 16113808892737770805000 = (57173787028892984642589 : Int) * 16113808892737770805000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G028082X + frequencyEdge 3) = q11EdgeS005G028082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G028082F03LogArgument_exact : q11EdgeS005G028082F03U ^ 2 + q11EdgeS005G028082Y ^ 2 = q11EdgeS005G028082F03LogArgument := by
  have hBridge1 : q11EdgeS005G028082F03U = N3.frac (57173787028892984642589) (16113808892737770805000) := by simp only [q11EdgeS005G028082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (57173787028892984642589 : Int) * (57173787028892984642589 : Int) * (259654837031674863180278301880710348025000000 : Int) = (3268841923225211700334113790642883804072622921 : Int) * 16113808892737770805000 * 16113808892737770805000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F03U * q11EdgeS005G028082F03U) = N3.frac (3268841923225211700334113790642883804072622921) (259654837031674863180278301880710348025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F03U ^ 2) = (q11EdgeS005G028082F03U * q11EdgeS005G028082F03U) := pow_two q11EdgeS005G028082F03U
  have hBridge8 : (q11EdgeS005G028082F03U ^ 2) = N3.frac (3268841923225211700334113790642883804072622921) (259654837031674863180278301880710348025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3268841923225211700334113790642883804072622921 : Int) * 10386193481266994527211132075228413921 + (3897365010720307193925025000000000000 : Int) * 259654837031674863180278301880710348025000000) * (259654837031674863180278301880710348025000000 : Int) = (3366276048493219380182239415642883804072622921 : Int) * 259654837031674863180278301880710348025000000 * 10386193481266994527211132075228413921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G028082F03U ^ 2) + (q11EdgeS005G028082Y ^ 2)) = N3.frac (3366276048493219380182239415642883804072622921) (259654837031674863180278301880710348025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G028082F03LogArgument = N3.frac (3366276048493219380182239415642883804072622921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3366276048493219380182239415642883804072622921 : Int) * 259654837031674863180278301880710348025000000 = (3366276048493219380182239415642883804072622921 : Int) * 259654837031674863180278301880710348025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G028082F03U ^ 2) + (q11EdgeS005G028082Y ^ 2)) = q11EdgeS005G028082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G028082F03AtanArgument_exact : q11EdgeS005G028082F03U / q11EdgeS005G028082Y = q11EdgeS005G028082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G028082F03U = N3.frac (57173787028892984642589) (16113808892737770805000) := by simp only [q11EdgeS005G028082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082Y = N3.frac (1974174513745000000) (3222761778547554161) := by simp only [q11EdgeS005G028082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1974174513745000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (57173787028892984642589 : Int) * 3222761778547554161 * (9870872568725000000000 : Int) = (57173787028892984642589 : Int) * 16113808892737770805000 * (1974174513745000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F03U / q11EdgeS005G028082Y) = N3.frac (57173787028892984642589) (9870872568725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G028082F03AtanArgument = N3.frac (57173787028892984642589) (9870872568725000000000) := by simp only [q11EdgeS005G028082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (57173787028892984642589 : Int) * 9870872568725000000000 = (57173787028892984642589 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G028082F03U / q11EdgeS005G028082Y) = q11EdgeS005G028082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G028082F03LogK : Int := 4
def q11EdgeS005G028082F03LogDown : Rat := ((890908604845 : Rat) / 1099511627776)
def q11EdgeS005G028082F03LogUp : Rat := ((445454302423 : Rat) / 549755813888)
def q11EdgeS005G028082F03LogY : Rat := ((-208603022931 : Rat) / 1990420232621)
theorem q11EdgeS005G028082F03LogK_exact : logRed q11EdgeS005G028082F03LogArgument = q11EdgeS005G028082F03LogK := by
  have hBridge1 : q11EdgeS005G028082F03LogArgument = N3.frac (3366276048493219380182239415642883804072622921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (259654837031674863180278301880710348025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (13919803670335626768324394735078084538375481 : Int) * 3366276048493219380182239415642883804072622921 + (-180462271494147854796327494346667587354733601 : Int) * 259654837031674863180278301880710348025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G028082F03LogArgument.num = (3366276048493219380182239415642883804072622921 : Int) ∧ q11EdgeS005G028082F03LogArgument.den = (259654837031674863180278301880710348025000000 : Nat) := N3.canonical hInt2 (13919803670335626768324394735078084538375481) (-180462271494147854796327494346667587354733601) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 151 ≤ 3366276048493219380182239415642883804072622921 := by decide +kernel
  have hInt6 : (3366276048493219380182239415642883804072622921 : Nat) < 2 ^ (151 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 3366276048493219380182239415642883804072622921 = 151 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 147 ≤ 259654837031674863180278301880710348025000000 := by decide +kernel
  have hInt9 : (259654837031674863180278301880710348025000000 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 259654837031674863180278301880710348025000000 = 147 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4154477392506797810884452830091365568400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3366276048493219380182239415642883804072622921 : Int) * 1 * (4154477392506797810884452830091365568400000000 : Int) = (3366276048493219380182239415642883804072622921 : Int) * 259654837031674863180278301880710348025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082F03LogArgument / pow2z (4 : Int)) = N3.frac (3366276048493219380182239415642883804072622921) (4154477392506797810884452830091365568400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4154477392506797810884452830091365568400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (3366276048493219380182239415642883804072622921 : Int) * 3 ≤ (4 : Int) * 4154477392506797810884452830091365568400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G028082F03LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (4154477392506797810884452830091365568400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 4154477392506797810884452830091365568400000000 ≤ (3366276048493219380182239415642883804072622921 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G028082F03LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (151 : Int) - 147 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G028082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G028082F03LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3366276048493219380182239415642883804072622921 : Int) - (Nat.log2 259654837031674863180278301880710348025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G028082F03LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G028082F03LogDown_exact : rdn (q11EdgeS005G028082F03LogArgument / pow2z q11EdgeS005G028082F03LogK) = q11EdgeS005G028082F03LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G028082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G028082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G028082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F03LogArgument = N3.frac (3366276048493219380182239415642883804072622921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4154477392506797810884452830091365568400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3366276048493219380182239415642883804072622921 : Int) * 1 * (4154477392506797810884452830091365568400000000 : Int) = (3366276048493219380182239415642883804072622921 : Int) * 259654837031674863180278301880710348025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F03LogArgument / pow2z q11EdgeS005G028082F03LogK) = N3.frac (3366276048493219380182239415642883804072622921) (4154477392506797810884452830091365568400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4154477392506797810884452830091365568400000000 : Nat) := by decide +kernel
  have hInt17 : (890908604845 : Int) * 4154477392506797810884452830091365568400000000 ≤ (3366276048493219380182239415642883804072622921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3366276048493219380182239415642883804072622921 : Int) * 1099511627776 < ((890908604845 : Int)+1) * 4154477392506797810884452830091365568400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G028082F03LogArgument / pow2z q11EdgeS005G028082F03LogK)) = N3.frac (890908604845) 1099511627776 := root129_rdn_cert (890908604845 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G028082F03LogDown = N3.frac (890908604845) (1099511627776) := by simp only [q11EdgeS005G028082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (890908604845 : Int) * 1099511627776 = (890908604845 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G028082F03LogArgument / pow2z q11EdgeS005G028082F03LogK)) = q11EdgeS005G028082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G028082F03LogUp_exact : rup (q11EdgeS005G028082F03LogArgument / pow2z q11EdgeS005G028082F03LogK) = q11EdgeS005G028082F03LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G028082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G028082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G028082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F03LogArgument = N3.frac (3366276048493219380182239415642883804072622921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4154477392506797810884452830091365568400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3366276048493219380182239415642883804072622921 : Int) * 1 * (4154477392506797810884452830091365568400000000 : Int) = (3366276048493219380182239415642883804072622921 : Int) * 259654837031674863180278301880710348025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F03LogArgument / pow2z q11EdgeS005G028082F03LogK) = N3.frac (3366276048493219380182239415642883804072622921) (4154477392506797810884452830091365568400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4154477392506797810884452830091365568400000000 : Nat) := by decide +kernel
  have hInt17 : ((890908604846 : Int)-1) * 4154477392506797810884452830091365568400000000 < (3366276048493219380182239415642883804072622921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3366276048493219380182239415642883804072622921 : Int) * 1099511627776 ≤ (890908604846 : Int) * 4154477392506797810884452830091365568400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G028082F03LogArgument / pow2z q11EdgeS005G028082F03LogK)) = N3.frac (890908604846) 1099511627776 := root129_rup_cert (890908604846 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G028082F03LogUp = N3.frac (445454302423) (549755813888) := by simp only [q11EdgeS005G028082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (890908604846 : Int) * 549755813888 = (445454302423 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G028082F03LogArgument / pow2z q11EdgeS005G028082F03LogK)) = q11EdgeS005G028082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G028082F03LogY_exact : logCoordinate q11EdgeS005G028082F03LogDown = q11EdgeS005G028082F03LogY := by
  have hBridge1 : q11EdgeS005G028082F03LogDown = N3.frac (890908604845) (1099511627776) := by simp only [q11EdgeS005G028082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((890908604845 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-208603022931 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G028082F03LogDown - (1 : Rat)) = N3.frac (-208603022931) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((890908604845 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1990420232621 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G028082F03LogDown + (1 : Rat)) = N3.frac (1990420232621) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1990420232621 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1990420232621 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-208603022931 : Int) * 1099511627776 * (1990420232621 : Int) = (-208603022931 : Int) * 1099511627776 * (1990420232621 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G028082F03LogDown - (1 : Rat)) / (q11EdgeS005G028082F03LogDown + (1 : Rat))) = N3.frac (-208603022931) (1990420232621) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G028082F03LogDown = ((q11EdgeS005G028082F03LogDown - (1 : Rat)) / (q11EdgeS005G028082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G028082F03LogDown = N3.frac (-208603022931) (1990420232621) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G028082F03LogY = N3.frac (-208603022931) (1990420232621) := by simp only [q11EdgeS005G028082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1990420232621 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1990420232621 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-208603022931 : Int) * 1990420232621 = (-208603022931 : Int) * 1990420232621 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G028082F03LogDown = q11EdgeS005G028082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G028082F03LogH0 : Rat := ((377143120122323336866034525456108564034366811084391105480983126719572797216180974932620410983021102236233711339568037543728492 : Rat) / 375758233829733860178269951504155882823870790457511388718561261455486731783939127945796100981298872277453664791135091564917385)
def q11EdgeS005G028082F03LogH1 : Rat := ((95475991285194303582221936888584173908070857233265862906585743327213774009206956205870995823767552961 : Rat) / 284537954637987634090354724895970009657474572018084645278084497355459279272492919495117079540991145955)
def q11EdgeS005G028082F03LogH2 : Rat := ((4825946636907403764175920018500181766505142718569915659294879440700676690272 : Rat) / 23940289361180481948891602376185738564210835705955058554887955788002550862585)
def q11EdgeS005G028082F03LogH3 : Rat := ((174140283089019900127056043237031293144841667316391 : Rat) / 1208564506818593384343135394700906100809254936343837)
def q11EdgeS005G028082F03LogH4 : Rat := ((43971136717280955084302900 : Rat) / 392215497540276539500434459)
def q11EdgeS005G028082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G028082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G028082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G028082F03LogP1 : Rat := ((43515221175951311830761 : Rat) / 3961772702427035752529641)
def q11EdgeS005G028082F03LogP2 : Rat := ((1893574473991961470069823161327695845505839121 : Rat) / 15695642945696017978482277853258520789730583588881)
def q11EdgeS005G028082F03LogP3 : Rat := ((82399312048895868341702088004401887748417390094524520803314045001081 : Rat) / 62182569769299953114004162016066853413534638197285866376332352696110521721)
def q11EdgeS005G028082F03LogP4 : Rat := ((3585624288553933565831528889931655953422229383040240042768290969933149743636177706334052641 : Rat) / 246353207478777172372601493416424250785692270145527831409596967407324051318175687874560242026832161)
def q11EdgeS005G028082F03LogP5 : Rat := ((156029233970287486839780753111577400110750355449798325363767739112615089879849070711132189130132854618746257089801 : Rat) / 975995412544763273190311562348456838503560494694834775892366912871394108529712020638431431120256811110269259197753484584201)
def q11EdgeS005G028082F03LogP6 : Rat := ((6789646626131315824388471861941401541477197256411751262149344637345181697956148174317045527640233732893328068464616908238789965291168561 : Rat) / 3866671983113856424239075202911514416526186455951321774462031988591516977093001805811071490023584004098069594334981900668315038991894034682812801841)
theorem q11EdgeS005G028082F03LogH6_exact : hsum (q11EdgeS005G028082F03LogY ^ 2) 6 0 = q11EdgeS005G028082F03LogH6 := by
  have hBridge1 : q11EdgeS005G028082F03LogY = N3.frac (-208603022931) (1990420232621) := by simp only [q11EdgeS005G028082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1990420232621 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1990420232621 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3961772702427035752529641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-208603022931 : Int) * (-208603022931 : Int) * (3961772702427035752529641 : Int) = (43515221175951311830761 : Int) * 1990420232621 * 1990420232621 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogY) = N3.frac (43515221175951311830761) (3961772702427035752529641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F03LogY ^ 2) = (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogY) := pow_two q11EdgeS005G028082F03LogY
  have hBridge8 : (q11EdgeS005G028082F03LogY ^ 2) = N3.frac (43515221175951311830761) (3961772702427035752529641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G028082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G028082F03LogH5_exact : hsum (q11EdgeS005G028082F03LogY ^ 2) 5 1 = q11EdgeS005G028082F03LogH5 := by
  have hBridge1 : q11EdgeS005G028082F03LogY = N3.frac (-208603022931) (1990420232621) := by simp only [q11EdgeS005G028082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1990420232621 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1990420232621 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3961772702427035752529641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-208603022931 : Int) * (-208603022931 : Int) * (3961772702427035752529641 : Int) = (43515221175951311830761 : Int) * 1990420232621 * 1990420232621 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogY) = N3.frac (43515221175951311830761) (3961772702427035752529641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F03LogY ^ 2) = (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogY) := pow_two q11EdgeS005G028082F03LogY
  have hBridge8 : (q11EdgeS005G028082F03LogY ^ 2) = N3.frac (43515221175951311830761) (3961772702427035752529641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3961772702427035752529641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43515221175951311830761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3961772702427035752529641 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082F03LogY ^ 2) * q11EdgeS005G028082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G028082F03LogY ^ 2) * q11EdgeS005G028082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G028082F03LogY ^ 2) * q11EdgeS005G028082F03LogH6)) = q11EdgeS005G028082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082F03LogY ^ 2) 5 0 q11EdgeS005G028082F03LogH6 q11EdgeS005G028082F03LogH5 q11EdgeS005G028082F03LogH6_exact hBridge32
theorem q11EdgeS005G028082F03LogH4_exact : hsum (q11EdgeS005G028082F03LogY ^ 2) 4 2 = q11EdgeS005G028082F03LogH4 := by
  have hBridge1 : q11EdgeS005G028082F03LogY = N3.frac (-208603022931) (1990420232621) := by simp only [q11EdgeS005G028082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1990420232621 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1990420232621 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3961772702427035752529641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-208603022931 : Int) * (-208603022931 : Int) * (3961772702427035752529641 : Int) = (43515221175951311830761 : Int) * 1990420232621 * 1990420232621 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogY) = N3.frac (43515221175951311830761) (3961772702427035752529641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F03LogY ^ 2) = (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogY) := pow_two q11EdgeS005G028082F03LogY
  have hBridge8 : (q11EdgeS005G028082F03LogY ^ 2) = N3.frac (43515221175951311830761) (3961772702427035752529641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F03LogH4 = N3.frac (43971136717280955084302900) (392215497540276539500434459) := by simp only [q11EdgeS005G028082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3961772702427035752529641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (43579499726697393277826051 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43515221175951311830761 : Int) * (1 : Int) * (43579499726697393277826051 : Int) = (43515221175951311830761 : Int) * 3961772702427035752529641 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082F03LogY ^ 2) * q11EdgeS005G028082F03LogH5) = N3.frac (43515221175951311830761) (43579499726697393277826051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43579499726697393277826051 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (392215497540276539500434459 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 43579499726697393277826051 + (43515221175951311830761 : Int) * 9) * (392215497540276539500434459 : Int) = (43971136717280955084302900 : Int) * 9 * 43579499726697393277826051 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G028082F03LogY ^ 2) * q11EdgeS005G028082F03LogH5)) = N3.frac (43971136717280955084302900) (392215497540276539500434459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (392215497540276539500434459 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (392215497540276539500434459 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (43971136717280955084302900 : Int) * 392215497540276539500434459 = (43971136717280955084302900 : Int) * 392215497540276539500434459 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G028082F03LogY ^ 2) * q11EdgeS005G028082F03LogH5)) = q11EdgeS005G028082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082F03LogY ^ 2) 4 1 q11EdgeS005G028082F03LogH5 q11EdgeS005G028082F03LogH4 q11EdgeS005G028082F03LogH5_exact hBridge32
theorem q11EdgeS005G028082F03LogH3_exact : hsum (q11EdgeS005G028082F03LogY ^ 2) 3 3 = q11EdgeS005G028082F03LogH3 := by
  have hBridge1 : q11EdgeS005G028082F03LogY = N3.frac (-208603022931) (1990420232621) := by simp only [q11EdgeS005G028082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1990420232621 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1990420232621 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3961772702427035752529641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-208603022931 : Int) * (-208603022931 : Int) * (3961772702427035752529641 : Int) = (43515221175951311830761 : Int) * 1990420232621 * 1990420232621 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogY) = N3.frac (43515221175951311830761) (3961772702427035752529641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F03LogY ^ 2) = (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogY) := pow_two q11EdgeS005G028082F03LogY
  have hBridge8 : (q11EdgeS005G028082F03LogY ^ 2) = N3.frac (43515221175951311830761) (3961772702427035752529641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F03LogH3 = N3.frac (174140283089019900127056043237031293144841667316391) (1208564506818593384343135394700906100809254936343837) := by simp only [q11EdgeS005G028082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082F03LogH4 = N3.frac (43971136717280955084302900) (392215497540276539500434459) := by simp only [q11EdgeS005G028082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3961772702427035752529641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (392215497540276539500434459 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (172652072402656197763305056385843728687036419477691 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43515221175951311830761 : Int) * (43971136717280955084302900 : Int) * (172652072402656197763305056385843728687036419477691 : Int) = (212601526623386051964426693026794922543606834100 : Int) * 3961772702427035752529641 * 392215497540276539500434459 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082F03LogY ^ 2) * q11EdgeS005G028082F03LogH4) = N3.frac (212601526623386051964426693026794922543606834100) (172652072402656197763305056385843728687036419477691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (172652072402656197763305056385843728687036419477691 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1208564506818593384343135394700906100809254936343837 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 172652072402656197763305056385843728687036419477691 + (212601526623386051964426693026794922543606834100 : Int) * 7) * (1208564506818593384343135394700906100809254936343837 : Int) = (174140283089019900127056043237031293144841667316391 : Int) * 7 * 172652072402656197763305056385843728687036419477691 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G028082F03LogY ^ 2) * q11EdgeS005G028082F03LogH4)) = N3.frac (174140283089019900127056043237031293144841667316391) (1208564506818593384343135394700906100809254936343837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1208564506818593384343135394700906100809254936343837 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1208564506818593384343135394700906100809254936343837 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (174140283089019900127056043237031293144841667316391 : Int) * 1208564506818593384343135394700906100809254936343837 = (174140283089019900127056043237031293144841667316391 : Int) * 1208564506818593384343135394700906100809254936343837 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G028082F03LogY ^ 2) * q11EdgeS005G028082F03LogH4)) = q11EdgeS005G028082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082F03LogY ^ 2) 3 2 q11EdgeS005G028082F03LogH4 q11EdgeS005G028082F03LogH3 q11EdgeS005G028082F03LogH4_exact hBridge32
theorem q11EdgeS005G028082F03LogH2_exact : hsum (q11EdgeS005G028082F03LogY ^ 2) 2 4 = q11EdgeS005G028082F03LogH2 := by
  have hBridge1 : q11EdgeS005G028082F03LogY = N3.frac (-208603022931) (1990420232621) := by simp only [q11EdgeS005G028082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1990420232621 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1990420232621 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3961772702427035752529641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-208603022931 : Int) * (-208603022931 : Int) * (3961772702427035752529641 : Int) = (43515221175951311830761 : Int) * 1990420232621 * 1990420232621 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogY) = N3.frac (43515221175951311830761) (3961772702427035752529641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F03LogY ^ 2) = (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogY) := pow_two q11EdgeS005G028082F03LogY
  have hBridge8 : (q11EdgeS005G028082F03LogY ^ 2) = N3.frac (43515221175951311830761) (3961772702427035752529641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F03LogH2 = N3.frac (4825946636907403764175920018500181766505142718569915659294879440700676690272) (23940289361180481948891602376185738564210835705955058554887955788002550862585) := by simp only [q11EdgeS005G028082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082F03LogH3 = N3.frac (174140283089019900127056043237031293144841667316391) (1208564506818593384343135394700906100809254936343837) := by simp only [q11EdgeS005G028082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3961772702427035752529641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1208564506818593384343135394700906100809254936343837 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4788057872236096389778320475237147712842167141191011710977591157600510172517 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43515221175951311830761 : Int) * (174140283089019900127056043237031293144841667316391 : Int) * (4788057872236096389778320475237147712842167141191011710977591157600510172517 : Int) = (7577752934261474879519908652606810732595115475780789663457656620033303551 : Int) * 3961772702427035752529641 * 1208564506818593384343135394700906100809254936343837 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082F03LogY ^ 2) * q11EdgeS005G028082F03LogH3) = N3.frac (7577752934261474879519908652606810732595115475780789663457656620033303551) (4788057872236096389778320475237147712842167141191011710977591157600510172517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4788057872236096389778320475237147712842167141191011710977591157600510172517 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (23940289361180481948891602376185738564210835705955058554887955788002550862585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4788057872236096389778320475237147712842167141191011710977591157600510172517 + (7577752934261474879519908652606810732595115475780789663457656620033303551 : Int) * 5) * (23940289361180481948891602376185738564210835705955058554887955788002550862585 : Int) = (4825946636907403764175920018500181766505142718569915659294879440700676690272 : Int) * 5 * 4788057872236096389778320475237147712842167141191011710977591157600510172517 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G028082F03LogY ^ 2) * q11EdgeS005G028082F03LogH3)) = N3.frac (4825946636907403764175920018500181766505142718569915659294879440700676690272) (23940289361180481948891602376185738564210835705955058554887955788002550862585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23940289361180481948891602376185738564210835705955058554887955788002550862585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (23940289361180481948891602376185738564210835705955058554887955788002550862585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4825946636907403764175920018500181766505142718569915659294879440700676690272 : Int) * 23940289361180481948891602376185738564210835705955058554887955788002550862585 = (4825946636907403764175920018500181766505142718569915659294879440700676690272 : Int) * 23940289361180481948891602376185738564210835705955058554887955788002550862585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G028082F03LogY ^ 2) * q11EdgeS005G028082F03LogH3)) = q11EdgeS005G028082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082F03LogY ^ 2) 2 3 q11EdgeS005G028082F03LogH3 q11EdgeS005G028082F03LogH2 q11EdgeS005G028082F03LogH3_exact hBridge32
theorem q11EdgeS005G028082F03LogH1_exact : hsum (q11EdgeS005G028082F03LogY ^ 2) 1 5 = q11EdgeS005G028082F03LogH1 := by
  have hBridge1 : q11EdgeS005G028082F03LogY = N3.frac (-208603022931) (1990420232621) := by simp only [q11EdgeS005G028082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1990420232621 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1990420232621 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3961772702427035752529641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-208603022931 : Int) * (-208603022931 : Int) * (3961772702427035752529641 : Int) = (43515221175951311830761 : Int) * 1990420232621 * 1990420232621 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogY) = N3.frac (43515221175951311830761) (3961772702427035752529641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F03LogY ^ 2) = (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogY) := pow_two q11EdgeS005G028082F03LogY
  have hBridge8 : (q11EdgeS005G028082F03LogY ^ 2) = N3.frac (43515221175951311830761) (3961772702427035752529641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F03LogH1 = N3.frac (95475991285194303582221936888584173908070857233265862906585743327213774009206956205870995823767552961) (284537954637987634090354724895970009657474572018084645278084497355459279272492919495117079540991145955) := by simp only [q11EdgeS005G028082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082F03LogH2 = N3.frac (4825946636907403764175920018500181766505142718569915659294879440700676690272) (23940289361180481948891602376185738564210835705955058554887955788002550862585) := by simp only [q11EdgeS005G028082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3961772702427035752529641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (23940289361180481948891602376185738564210835705955058554887955788002550862585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (94845984879329211363451574965323336552491524006028215092694832451819759757497639831705693180330381985 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43515221175951311830761 : Int) * (4825946636907403764175920018500181766505142718569915659294879440700676690272 : Int) * (94845984879329211363451574965323336552491524006028215092694832451819759757497639831705693180330381985 : Int) = (210002135288364072923453974420279118526444409079215937963636958464671417236438791388434214479056992 : Int) * 3961772702427035752529641 * 23940289361180481948891602376185738564210835705955058554887955788002550862585 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082F03LogY ^ 2) * q11EdgeS005G028082F03LogH2) = N3.frac (210002135288364072923453974420279118526444409079215937963636958464671417236438791388434214479056992) (94845984879329211363451574965323336552491524006028215092694832451819759757497639831705693180330381985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (94845984879329211363451574965323336552491524006028215092694832451819759757497639831705693180330381985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (284537954637987634090354724895970009657474572018084645278084497355459279272492919495117079540991145955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 94845984879329211363451574965323336552491524006028215092694832451819759757497639831705693180330381985 + (210002135288364072923453974420279118526444409079215937963636958464671417236438791388434214479056992 : Int) * 3) * (284537954637987634090354724895970009657474572018084645278084497355459279272492919495117079540991145955 : Int) = (95475991285194303582221936888584173908070857233265862906585743327213774009206956205870995823767552961 : Int) * 3 * 94845984879329211363451574965323336552491524006028215092694832451819759757497639831705693180330381985 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G028082F03LogY ^ 2) * q11EdgeS005G028082F03LogH2)) = N3.frac (95475991285194303582221936888584173908070857233265862906585743327213774009206956205870995823767552961) (284537954637987634090354724895970009657474572018084645278084497355459279272492919495117079540991145955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (284537954637987634090354724895970009657474572018084645278084497355459279272492919495117079540991145955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (284537954637987634090354724895970009657474572018084645278084497355459279272492919495117079540991145955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (95475991285194303582221936888584173908070857233265862906585743327213774009206956205870995823767552961 : Int) * 284537954637987634090354724895970009657474572018084645278084497355459279272492919495117079540991145955 = (95475991285194303582221936888584173908070857233265862906585743327213774009206956205870995823767552961 : Int) * 284537954637987634090354724895970009657474572018084645278084497355459279272492919495117079540991145955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G028082F03LogY ^ 2) * q11EdgeS005G028082F03LogH2)) = q11EdgeS005G028082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082F03LogY ^ 2) 1 4 q11EdgeS005G028082F03LogH2 q11EdgeS005G028082F03LogH1 q11EdgeS005G028082F03LogH2_exact hBridge32
theorem q11EdgeS005G028082F03LogH0_exact : hsum (q11EdgeS005G028082F03LogY ^ 2) 0 6 = q11EdgeS005G028082F03LogH0 := by
  have hBridge1 : q11EdgeS005G028082F03LogY = N3.frac (-208603022931) (1990420232621) := by simp only [q11EdgeS005G028082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1990420232621 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1990420232621 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3961772702427035752529641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-208603022931 : Int) * (-208603022931 : Int) * (3961772702427035752529641 : Int) = (43515221175951311830761 : Int) * 1990420232621 * 1990420232621 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogY) = N3.frac (43515221175951311830761) (3961772702427035752529641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F03LogY ^ 2) = (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogY) := pow_two q11EdgeS005G028082F03LogY
  have hBridge8 : (q11EdgeS005G028082F03LogY ^ 2) = N3.frac (43515221175951311830761) (3961772702427035752529641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F03LogH0 = N3.frac (377143120122323336866034525456108564034366811084391105480983126719572797216180974932620410983021102236233711339568037543728492) (375758233829733860178269951504155882823870790457511388718561261455486731783939127945796100981298872277453664791135091564917385) := by simp only [q11EdgeS005G028082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082F03LogH1 = N3.frac (95475991285194303582221936888584173908070857233265862906585743327213774009206956205870995823767552961) (284537954637987634090354724895970009657474572018084645278084497355459279272492919495117079540991145955) := by simp only [q11EdgeS005G028082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3961772702427035752529641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (284537954637987634090354724895970009657474572018084645278084497355459279272492919495117079540991145955 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (375758233829733860178269951504155882823870790457511388718561261455486731783939127945796100981298872277453664791135091564917385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43515221175951311830761 : Int) * (95475991285194303582221936888584173908070857233265862906585743327213774009206956205870995823767552961 : Int) * (375758233829733860178269951504155882823870790457511388718561261455486731783939127945796100981298872277453664791135091564917385 : Int) = (1384886292589476687764573951952681210496020626879716762421865264086065432241846986824310001722229958780046548432945978811107 : Int) * 3961772702427035752529641 * 284537954637987634090354724895970009657474572018084645278084497355459279272492919495117079540991145955 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082F03LogY ^ 2) * q11EdgeS005G028082F03LogH1) = N3.frac (1384886292589476687764573951952681210496020626879716762421865264086065432241846986824310001722229958780046548432945978811107) (375758233829733860178269951504155882823870790457511388718561261455486731783939127945796100981298872277453664791135091564917385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (375758233829733860178269951504155882823870790457511388718561261455486731783939127945796100981298872277453664791135091564917385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (375758233829733860178269951504155882823870790457511388718561261455486731783939127945796100981298872277453664791135091564917385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 375758233829733860178269951504155882823870790457511388718561261455486731783939127945796100981298872277453664791135091564917385 + (1384886292589476687764573951952681210496020626879716762421865264086065432241846986824310001722229958780046548432945978811107 : Int) * 1) * (375758233829733860178269951504155882823870790457511388718561261455486731783939127945796100981298872277453664791135091564917385 : Int) = (377143120122323336866034525456108564034366811084391105480983126719572797216180974932620410983021102236233711339568037543728492 : Int) * 1 * 375758233829733860178269951504155882823870790457511388718561261455486731783939127945796100981298872277453664791135091564917385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G028082F03LogY ^ 2) * q11EdgeS005G028082F03LogH1)) = N3.frac (377143120122323336866034525456108564034366811084391105480983126719572797216180974932620410983021102236233711339568037543728492) (375758233829733860178269951504155882823870790457511388718561261455486731783939127945796100981298872277453664791135091564917385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (375758233829733860178269951504155882823870790457511388718561261455486731783939127945796100981298872277453664791135091564917385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (375758233829733860178269951504155882823870790457511388718561261455486731783939127945796100981298872277453664791135091564917385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (377143120122323336866034525456108564034366811084391105480983126719572797216180974932620410983021102236233711339568037543728492 : Int) * 375758233829733860178269951504155882823870790457511388718561261455486731783939127945796100981298872277453664791135091564917385 = (377143120122323336866034525456108564034366811084391105480983126719572797216180974932620410983021102236233711339568037543728492 : Int) * 375758233829733860178269951504155882823870790457511388718561261455486731783939127945796100981298872277453664791135091564917385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G028082F03LogY ^ 2) * q11EdgeS005G028082F03LogH1)) = q11EdgeS005G028082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082F03LogY ^ 2) 0 5 q11EdgeS005G028082F03LogH1 q11EdgeS005G028082F03LogH0 q11EdgeS005G028082F03LogH1_exact hBridge32
theorem q11EdgeS005G028082F03LogP0_exact : (q11EdgeS005G028082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G028082F03LogP0 := by
  have hBridge1 : q11EdgeS005G028082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G028082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G028082F03LogP1_exact : (q11EdgeS005G028082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G028082F03LogP1 := by
  have hBridge1 : q11EdgeS005G028082F03LogP1 = N3.frac (43515221175951311830761) (3961772702427035752529641) := by simp only [q11EdgeS005G028082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F03LogY = N3.frac (-208603022931) (1990420232621) := by simp only [q11EdgeS005G028082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1990420232621 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1990420232621 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3961772702427035752529641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-208603022931 : Int) * (-208603022931 : Int) * (3961772702427035752529641 : Int) = (43515221175951311830761 : Int) * 1990420232621 * 1990420232621 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogY) = N3.frac (43515221175951311830761) (3961772702427035752529641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F03LogY ^ 2) = (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogY) := pow_two q11EdgeS005G028082F03LogY
  have hBridge10 : (q11EdgeS005G028082F03LogY ^ 2) = N3.frac (43515221175951311830761) (3961772702427035752529641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3961772702427035752529641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3961772702427035752529641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (43515221175951311830761 : Int) * (3961772702427035752529641 : Int) = (43515221175951311830761 : Int) * 1 * 3961772702427035752529641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F03LogP0 * (q11EdgeS005G028082F03LogY ^ 2)) = N3.frac (43515221175951311830761) (3961772702427035752529641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3961772702427035752529641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3961772702427035752529641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (43515221175951311830761 : Int) * 3961772702427035752529641 = (43515221175951311830761 : Int) * 3961772702427035752529641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082F03LogP0 * (q11EdgeS005G028082F03LogY ^ 2)) = q11EdgeS005G028082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F03LogY ^ 2) 0 q11EdgeS005G028082F03LogP0 q11EdgeS005G028082F03LogP1 q11EdgeS005G028082F03LogP0_exact hBridge19
theorem q11EdgeS005G028082F03LogP2_exact : (q11EdgeS005G028082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G028082F03LogP2 := by
  have hBridge1 : q11EdgeS005G028082F03LogP2 = N3.frac (1893574473991961470069823161327695845505839121) (15695642945696017978482277853258520789730583588881) := by simp only [q11EdgeS005G028082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082F03LogP1 = N3.frac (43515221175951311830761) (3961772702427035752529641) := by simp only [q11EdgeS005G028082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F03LogY = N3.frac (-208603022931) (1990420232621) := by simp only [q11EdgeS005G028082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1990420232621 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1990420232621 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3961772702427035752529641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-208603022931 : Int) * (-208603022931 : Int) * (3961772702427035752529641 : Int) = (43515221175951311830761 : Int) * 1990420232621 * 1990420232621 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogY) = N3.frac (43515221175951311830761) (3961772702427035752529641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F03LogY ^ 2) = (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogY) := pow_two q11EdgeS005G028082F03LogY
  have hBridge10 : (q11EdgeS005G028082F03LogY ^ 2) = N3.frac (43515221175951311830761) (3961772702427035752529641) := hBridge9.trans hBridge8
  have hInt11 : (3961772702427035752529641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3961772702427035752529641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15695642945696017978482277853258520789730583588881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (43515221175951311830761 : Int) * (43515221175951311830761 : Int) * (15695642945696017978482277853258520789730583588881 : Int) = (1893574473991961470069823161327695845505839121 : Int) * 3961772702427035752529641 * 3961772702427035752529641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F03LogP1 * (q11EdgeS005G028082F03LogY ^ 2)) = N3.frac (1893574473991961470069823161327695845505839121) (15695642945696017978482277853258520789730583588881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15695642945696017978482277853258520789730583588881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15695642945696017978482277853258520789730583588881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1893574473991961470069823161327695845505839121 : Int) * 15695642945696017978482277853258520789730583588881 = (1893574473991961470069823161327695845505839121 : Int) * 15695642945696017978482277853258520789730583588881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082F03LogP1 * (q11EdgeS005G028082F03LogY ^ 2)) = q11EdgeS005G028082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F03LogY ^ 2) 1 q11EdgeS005G028082F03LogP1 q11EdgeS005G028082F03LogP2 q11EdgeS005G028082F03LogP1_exact hBridge19
theorem q11EdgeS005G028082F03LogP3_exact : (q11EdgeS005G028082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G028082F03LogP3 := by
  have hBridge1 : q11EdgeS005G028082F03LogP3 = N3.frac (82399312048895868341702088004401887748417390094524520803314045001081) (62182569769299953114004162016066853413534638197285866376332352696110521721) := by simp only [q11EdgeS005G028082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082F03LogP2 = N3.frac (1893574473991961470069823161327695845505839121) (15695642945696017978482277853258520789730583588881) := by simp only [q11EdgeS005G028082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F03LogY = N3.frac (-208603022931) (1990420232621) := by simp only [q11EdgeS005G028082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1990420232621 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1990420232621 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3961772702427035752529641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-208603022931 : Int) * (-208603022931 : Int) * (3961772702427035752529641 : Int) = (43515221175951311830761 : Int) * 1990420232621 * 1990420232621 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogY) = N3.frac (43515221175951311830761) (3961772702427035752529641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F03LogY ^ 2) = (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogY) := pow_two q11EdgeS005G028082F03LogY
  have hBridge10 : (q11EdgeS005G028082F03LogY ^ 2) = N3.frac (43515221175951311830761) (3961772702427035752529641) := hBridge9.trans hBridge8
  have hInt11 : (15695642945696017978482277853258520789730583588881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3961772702427035752529641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (62182569769299953114004162016066853413534638197285866376332352696110521721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1893574473991961470069823161327695845505839121 : Int) * (43515221175951311830761 : Int) * (62182569769299953114004162016066853413534638197285866376332352696110521721 : Int) = (82399312048895868341702088004401887748417390094524520803314045001081 : Int) * 15695642945696017978482277853258520789730583588881 * 3961772702427035752529641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F03LogP2 * (q11EdgeS005G028082F03LogY ^ 2)) = N3.frac (82399312048895868341702088004401887748417390094524520803314045001081) (62182569769299953114004162016066853413534638197285866376332352696110521721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62182569769299953114004162016066853413534638197285866376332352696110521721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (62182569769299953114004162016066853413534638197285866376332352696110521721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (82399312048895868341702088004401887748417390094524520803314045001081 : Int) * 62182569769299953114004162016066853413534638197285866376332352696110521721 = (82399312048895868341702088004401887748417390094524520803314045001081 : Int) * 62182569769299953114004162016066853413534638197285866376332352696110521721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082F03LogP2 * (q11EdgeS005G028082F03LogY ^ 2)) = q11EdgeS005G028082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F03LogY ^ 2) 2 q11EdgeS005G028082F03LogP2 q11EdgeS005G028082F03LogP3 q11EdgeS005G028082F03LogP2_exact hBridge19
theorem q11EdgeS005G028082F03LogP4_exact : (q11EdgeS005G028082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G028082F03LogP4 := by
  have hBridge1 : q11EdgeS005G028082F03LogP4 = N3.frac (3585624288553933565831528889931655953422229383040240042768290969933149743636177706334052641) (246353207478777172372601493416424250785692270145527831409596967407324051318175687874560242026832161) := by simp only [q11EdgeS005G028082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082F03LogP3 = N3.frac (82399312048895868341702088004401887748417390094524520803314045001081) (62182569769299953114004162016066853413534638197285866376332352696110521721) := by simp only [q11EdgeS005G028082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F03LogY = N3.frac (-208603022931) (1990420232621) := by simp only [q11EdgeS005G028082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1990420232621 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1990420232621 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3961772702427035752529641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-208603022931 : Int) * (-208603022931 : Int) * (3961772702427035752529641 : Int) = (43515221175951311830761 : Int) * 1990420232621 * 1990420232621 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogY) = N3.frac (43515221175951311830761) (3961772702427035752529641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F03LogY ^ 2) = (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogY) := pow_two q11EdgeS005G028082F03LogY
  have hBridge10 : (q11EdgeS005G028082F03LogY ^ 2) = N3.frac (43515221175951311830761) (3961772702427035752529641) := hBridge9.trans hBridge8
  have hInt11 : (62182569769299953114004162016066853413534638197285866376332352696110521721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3961772702427035752529641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (246353207478777172372601493416424250785692270145527831409596967407324051318175687874560242026832161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (82399312048895868341702088004401887748417390094524520803314045001081 : Int) * (43515221175951311830761 : Int) * (246353207478777172372601493416424250785692270145527831409596967407324051318175687874560242026832161 : Int) = (3585624288553933565831528889931655953422229383040240042768290969933149743636177706334052641 : Int) * 62182569769299953114004162016066853413534638197285866376332352696110521721 * 3961772702427035752529641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F03LogP3 * (q11EdgeS005G028082F03LogY ^ 2)) = N3.frac (3585624288553933565831528889931655953422229383040240042768290969933149743636177706334052641) (246353207478777172372601493416424250785692270145527831409596967407324051318175687874560242026832161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (246353207478777172372601493416424250785692270145527831409596967407324051318175687874560242026832161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (246353207478777172372601493416424250785692270145527831409596967407324051318175687874560242026832161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3585624288553933565831528889931655953422229383040240042768290969933149743636177706334052641 : Int) * 246353207478777172372601493416424250785692270145527831409596967407324051318175687874560242026832161 = (3585624288553933565831528889931655953422229383040240042768290969933149743636177706334052641 : Int) * 246353207478777172372601493416424250785692270145527831409596967407324051318175687874560242026832161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082F03LogP3 * (q11EdgeS005G028082F03LogY ^ 2)) = q11EdgeS005G028082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F03LogY ^ 2) 3 q11EdgeS005G028082F03LogP3 q11EdgeS005G028082F03LogP4 q11EdgeS005G028082F03LogP3_exact hBridge19
theorem q11EdgeS005G028082F03LogP5_exact : (q11EdgeS005G028082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G028082F03LogP5 := by
  have hBridge1 : q11EdgeS005G028082F03LogP5 = N3.frac (156029233970287486839780753111577400110750355449798325363767739112615089879849070711132189130132854618746257089801) (975995412544763273190311562348456838503560494694834775892366912871394108529712020638431431120256811110269259197753484584201) := by simp only [q11EdgeS005G028082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082F03LogP4 = N3.frac (3585624288553933565831528889931655953422229383040240042768290969933149743636177706334052641) (246353207478777172372601493416424250785692270145527831409596967407324051318175687874560242026832161) := by simp only [q11EdgeS005G028082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F03LogY = N3.frac (-208603022931) (1990420232621) := by simp only [q11EdgeS005G028082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1990420232621 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1990420232621 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3961772702427035752529641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-208603022931 : Int) * (-208603022931 : Int) * (3961772702427035752529641 : Int) = (43515221175951311830761 : Int) * 1990420232621 * 1990420232621 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogY) = N3.frac (43515221175951311830761) (3961772702427035752529641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F03LogY ^ 2) = (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogY) := pow_two q11EdgeS005G028082F03LogY
  have hBridge10 : (q11EdgeS005G028082F03LogY ^ 2) = N3.frac (43515221175951311830761) (3961772702427035752529641) := hBridge9.trans hBridge8
  have hInt11 : (246353207478777172372601493416424250785692270145527831409596967407324051318175687874560242026832161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3961772702427035752529641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (975995412544763273190311562348456838503560494694834775892366912871394108529712020638431431120256811110269259197753484584201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3585624288553933565831528889931655953422229383040240042768290969933149743636177706334052641 : Int) * (43515221175951311830761 : Int) * (975995412544763273190311562348456838503560494694834775892366912871394108529712020638431431120256811110269259197753484584201 : Int) = (156029233970287486839780753111577400110750355449798325363767739112615089879849070711132189130132854618746257089801 : Int) * 246353207478777172372601493416424250785692270145527831409596967407324051318175687874560242026832161 * 3961772702427035752529641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F03LogP4 * (q11EdgeS005G028082F03LogY ^ 2)) = N3.frac (156029233970287486839780753111577400110750355449798325363767739112615089879849070711132189130132854618746257089801) (975995412544763273190311562348456838503560494694834775892366912871394108529712020638431431120256811110269259197753484584201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (975995412544763273190311562348456838503560494694834775892366912871394108529712020638431431120256811110269259197753484584201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (975995412544763273190311562348456838503560494694834775892366912871394108529712020638431431120256811110269259197753484584201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (156029233970287486839780753111577400110750355449798325363767739112615089879849070711132189130132854618746257089801 : Int) * 975995412544763273190311562348456838503560494694834775892366912871394108529712020638431431120256811110269259197753484584201 = (156029233970287486839780753111577400110750355449798325363767739112615089879849070711132189130132854618746257089801 : Int) * 975995412544763273190311562348456838503560494694834775892366912871394108529712020638431431120256811110269259197753484584201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082F03LogP4 * (q11EdgeS005G028082F03LogY ^ 2)) = q11EdgeS005G028082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F03LogY ^ 2) 4 q11EdgeS005G028082F03LogP4 q11EdgeS005G028082F03LogP5 q11EdgeS005G028082F03LogP4_exact hBridge19
theorem q11EdgeS005G028082F03LogP6_exact : (q11EdgeS005G028082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G028082F03LogP6 := by
  have hBridge1 : q11EdgeS005G028082F03LogP6 = N3.frac (6789646626131315824388471861941401541477197256411751262149344637345181697956148174317045527640233732893328068464616908238789965291168561) (3866671983113856424239075202911514416526186455951321774462031988591516977093001805811071490023584004098069594334981900668315038991894034682812801841) := by simp only [q11EdgeS005G028082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082F03LogP5 = N3.frac (156029233970287486839780753111577400110750355449798325363767739112615089879849070711132189130132854618746257089801) (975995412544763273190311562348456838503560494694834775892366912871394108529712020638431431120256811110269259197753484584201) := by simp only [q11EdgeS005G028082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F03LogY = N3.frac (-208603022931) (1990420232621) := by simp only [q11EdgeS005G028082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1990420232621 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1990420232621 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3961772702427035752529641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-208603022931 : Int) * (-208603022931 : Int) * (3961772702427035752529641 : Int) = (43515221175951311830761 : Int) * 1990420232621 * 1990420232621 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogY) = N3.frac (43515221175951311830761) (3961772702427035752529641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F03LogY ^ 2) = (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogY) := pow_two q11EdgeS005G028082F03LogY
  have hBridge10 : (q11EdgeS005G028082F03LogY ^ 2) = N3.frac (43515221175951311830761) (3961772702427035752529641) := hBridge9.trans hBridge8
  have hInt11 : (975995412544763273190311562348456838503560494694834775892366912871394108529712020638431431120256811110269259197753484584201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3961772702427035752529641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3866671983113856424239075202911514416526186455951321774462031988591516977093001805811071490023584004098069594334981900668315038991894034682812801841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (156029233970287486839780753111577400110750355449798325363767739112615089879849070711132189130132854618746257089801 : Int) * (43515221175951311830761 : Int) * (3866671983113856424239075202911514416526186455951321774462031988591516977093001805811071490023584004098069594334981900668315038991894034682812801841 : Int) = (6789646626131315824388471861941401541477197256411751262149344637345181697956148174317045527640233732893328068464616908238789965291168561 : Int) * 975995412544763273190311562348456838503560494694834775892366912871394108529712020638431431120256811110269259197753484584201 * 3961772702427035752529641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F03LogP5 * (q11EdgeS005G028082F03LogY ^ 2)) = N3.frac (6789646626131315824388471861941401541477197256411751262149344637345181697956148174317045527640233732893328068464616908238789965291168561) (3866671983113856424239075202911514416526186455951321774462031988591516977093001805811071490023584004098069594334981900668315038991894034682812801841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3866671983113856424239075202911514416526186455951321774462031988591516977093001805811071490023584004098069594334981900668315038991894034682812801841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3866671983113856424239075202911514416526186455951321774462031988591516977093001805811071490023584004098069594334981900668315038991894034682812801841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6789646626131315824388471861941401541477197256411751262149344637345181697956148174317045527640233732893328068464616908238789965291168561 : Int) * 3866671983113856424239075202911514416526186455951321774462031988591516977093001805811071490023584004098069594334981900668315038991894034682812801841 = (6789646626131315824388471861941401541477197256411751262149344637345181697956148174317045527640233732893328068464616908238789965291168561 : Int) * 3866671983113856424239075202911514416526186455951321774462031988591516977093001805811071490023584004098069594334981900668315038991894034682812801841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082F03LogP5 * (q11EdgeS005G028082F03LogY ^ 2)) = q11EdgeS005G028082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F03LogY ^ 2) 5 q11EdgeS005G028082F03LogP5 q11EdgeS005G028082F03LogP6 q11EdgeS005G028082F03LogP5_exact hBridge19
def q11EdgeS005G028082F03LogPositive : QI := ⟨((2817178789575 : Rat) / 1099511627776), ((1408589394789 : Rat) / 549755813888)⟩
theorem q11EdgeS005G028082F03LogPositive_exact : logPos q11EdgeS005G028082F03LogArgument q11EdgeS005G028082F03LogK = q11EdgeS005G028082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G028082F03LogArgument q11EdgeS005G028082F03LogK q11EdgeS005G028082F03LogDown q11EdgeS005G028082F03LogUp q11EdgeS005G028082F03LogY q11EdgeS005G028082F03LogH0 q11EdgeS005G028082F03LogP6 q11EdgeS005G028082F03LogPositive
    q11EdgeS005G028082F03LogDown_exact q11EdgeS005G028082F03LogUp_exact q11EdgeS005G028082F03LogY_exact q11EdgeS005G028082F03LogH0_exact q11EdgeS005G028082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082F03LogDown = N3.frac (890908604845) (1099511627776) := by simp only [q11EdgeS005G028082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082F03LogUp = N3.frac (445454302423) (549755813888) := by simp only [q11EdgeS005G028082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G028082F03LogY = N3.frac (-208603022931) (1990420232621) := by simp only [q11EdgeS005G028082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G028082F03LogH0 = N3.frac (377143120122323336866034525456108564034366811084391105480983126719572797216180974932620410983021102236233711339568037543728492) (375758233829733860178269951504155882823870790457511388718561261455486731783939127945796100981298872277453664791135091564917385) := by simp only [q11EdgeS005G028082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G028082F03LogP6 = N3.frac (6789646626131315824388471861941401541477197256411751262149344637345181697956148174317045527640233732893328068464616908238789965291168561) (3866671983113856424239075202911514416526186455951321774462031988591516977093001805811071490023584004098069594334981900668315038991894034682812801841) := by simp only [q11EdgeS005G028082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (890908604845 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G028082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1990420232621 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-208603022931 : Int) * 1 < (0 : Int) * 1990420232621 := by decide +kernel
  have hBridge16 : q11EdgeS005G028082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G028082F03LogY) = N3.frac (208603022931) (1990420232621) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-208603022931) (1990420232621))
  have hInt18 : (1990420232621 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (375758233829733860178269951504155882823870790457511388718561261455486731783939127945796100981298872277453664791135091564917385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (747916791188634981682552365402236341138534517114086965349955461126669101714167153357575357194231707729214291527120066331278996374347016085 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-208603022931 : Int) * (377143120122323336866034525456108564034366811084391105480983126719572797216180974932620410983021102236233711339568037543728492 : Int) * (747916791188634981682552365402236341138534517114086965349955461126669101714167153357575357194231707729214291527120066331278996374347016085 : Int) = (-78673194935145902565261837788758318017286501764702582752821962967507123024210812878115351772209795241441956265643146063369063531914050052 : Int) * 1990420232621 * 375758233829733860178269951504155882823870790457511388718561261455486731783939127945796100981298872277453664791135091564917385 := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogH0) = N3.frac (-78673194935145902565261837788758318017286501764702582752821962967507123024210812878115351772209795241441956265643146063369063531914050052) (747916791188634981682552365402236341138534517114086965349955461126669101714167153357575357194231707729214291527120066331278996374347016085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (747916791188634981682552365402236341138534517114086965349955461126669101714167153357575357194231707729214291527120066331278996374347016085 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (747916791188634981682552365402236341138534517114086965349955461126669101714167153357575357194231707729214291527120066331278996374347016085 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-78673194935145902565261837788758318017286501764702582752821962967507123024210812878115351772209795241441956265643146063369063531914050052 : Int) * (747916791188634981682552365402236341138534517114086965349955461126669101714167153357575357194231707729214291527120066331278996374347016085 : Int) = (-157346389870291805130523675577516636034573003529405165505643925935014246048421625756230703544419590482883912531286292126738127063828100104 : Int) * 1 * 747916791188634981682552365402236341138534517114086965349955461126669101714167153357575357194231707729214291527120066331278996374347016085 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogH0)) = N3.frac (-157346389870291805130523675577516636034573003529405165505643925935014246048421625756230703544419590482883912531286292126738127063828100104) (747916791188634981682552365402236341138534517114086965349955461126669101714167153357575357194231707729214291527120066331278996374347016085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1990420232621 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3866671983113856424239075202911514416526186455951321774462031988591516977093001805811071490023584004098069594334981900668315038991894034682812801841 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7696302148098585487862335328297049301421447132392649456177140207864670439692723382673645984750003154213014299253281778526052335274358409846746498990959997055261 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (208603022931 : Int) * (6789646626131315824388471861941401541477197256411751262149344637345181697956148174317045527640233732893328068464616908238789965291168561 : Int) * (7696302148098585487862335328297049301421447132392649456177140207864670439692723382673645984750003154213014299253281778526052335274358409846746498990959997055261 : Int) = (1416340810844257658732111564868610451935046526892870835316007931730738816701107893439492433466506671700946644042830418871466625953326329422069272291 : Int) * 1990420232621 * 3866671983113856424239075202911514416526186455951321774462031988591516977093001805811071490023584004098069594334981900668315038991894034682812801841 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G028082F03LogY) * q11EdgeS005G028082F03LogP6) = N3.frac (1416340810844257658732111564868610451935046526892870835316007931730738816701107893439492433466506671700946644042830418871466625953326329422069272291) (7696302148098585487862335328297049301421447132392649456177140207864670439692723382673645984750003154213014299253281778526052335274358409846746498990959997055261) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1990420232621 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1990420232621 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3961772702427035752529641 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-208603022931 : Int) * (-208603022931 : Int) * (3961772702427035752529641 : Int) = (43515221175951311830761 : Int) * 1990420232621 * 1990420232621 := by decide +kernel
  have hBridge37 : (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogY) = N3.frac (43515221175951311830761) (3961772702427035752529641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G028082F03LogY ^ 2) = (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogY) := pow_two q11EdgeS005G028082F03LogY
  have hBridge39 : (q11EdgeS005G028082F03LogY ^ 2) = N3.frac (43515221175951311830761) (3961772702427035752529641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3961772702427035752529641 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3961772702427035752529641 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3961772702427035752529641 - (43515221175951311830761 : Int) * 1) * (3961772702427035752529641 : Int) = (3918257481251084440698880 : Int) * 1 * 3961772702427035752529641 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G028082F03LogY ^ 2)) = N3.frac (3918257481251084440698880) (3961772702427035752529641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7696302148098585487862335328297049301421447132392649456177140207864670439692723382673645984750003154213014299253281778526052335274358409846746498990959997055261 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3961772702427035752529641 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (7611767694618634203534696645915961694109426006892796410940807048579901209685178507712221072521360070947676169427509642113317201485669572756098176027212623380480 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3918257481251084440698880 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1416340810844257658732111564868610451935046526892870835316007931730738816701107893439492433466506671700946644042830418871466625953326329422069272291 : Int) * 3961772702427035752529641 * (7611767694618634203534696645915961694109426006892796410940807048579901209685178507712221072521360070947676169427509642113317201485669572756098176027212623380480 : Int) = (1416340810844257658732111564868610451935046526892870835316007931730738816701107893439492433466506671700946644042830418871466625953326329422069272291 : Int) * 7696302148098585487862335328297049301421447132392649456177140207864670439692723382673645984750003154213014299253281778526052335274358409846746498990959997055261 * (3918257481251084440698880 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G028082F03LogY) * q11EdgeS005G028082F03LogP6) / ((1 : Rat) - (q11EdgeS005G028082F03LogY ^ 2))) = N3.frac (1416340810844257658732111564868610451935046526892870835316007931730738816701107893439492433466506671700946644042830418871466625953326329422069272291) (7611767694618634203534696645915961694109426006892796410940807048579901209685178507712221072521360070947676169427509642113317201485669572756098176027212623380480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (7611767694618634203534696645915961694109426006892796410940807048579901209685178507712221072521360070947676169427509642113317201485669572756098176027212623380480 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (3805883847309317101767348322957980847054713003446398205470403524289950604842589253856110536260680035473838084713754821056658600742834786378049088013606311690240 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1416340810844257658732111564868610451935046526892870835316007931730738816701107893439492433466506671700946644042830418871466625953326329422069272291 : Int) * (3805883847309317101767348322957980847054713003446398205470403524289950604842589253856110536260680035473838084713754821056658600742834786378049088013606311690240 : Int) = (1416340810844257658732111564868610451935046526892870835316007931730738816701107893439492433466506671700946644042830418871466625953326329422069272291 : Int) * 1 * 7611767694618634203534696645915961694109426006892796410940807048579901209685178507712221072521360070947676169427509642113317201485669572756098176027212623380480 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G028082F03LogY) * q11EdgeS005G028082F03LogP6) / ((1 : Rat) - (q11EdgeS005G028082F03LogY ^ 2)))) = N3.frac (1416340810844257658732111564868610451935046526892870835316007931730738816701107893439492433466506671700946644042830418871466625953326329422069272291) (3805883847309317101767348322957980847054713003446398205470403524289950604842589253856110536260680035473838084713754821056658600742834786378049088013606311690240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS005G028082F03LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G028082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G028082F03LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G028082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((445454302423 : Int) * 1099511627776 - (890908604845 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G028082F03LogUp - q11EdgeS005G028082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (890908604845 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (890908604845 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (890908604845 : Int) = (1 : Int) * 1099511627776 * (890908604845 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G028082F03LogUp - q11EdgeS005G028082F03LogDown) / q11EdgeS005G028082F03LogDown) = N3.frac (1) (890908604845) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (747916791188634981682552365402236341138534517114086965349955461126669101714167153357575357194231707729214291527120066331278996374347016085 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3805883847309317101767348322957980847054713003446398205470403524289950604842589253856110536260680035473838084713754821056658600742834786378049088013606311690240 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (41864722320402488119440831552537789317601843037910380260174438767189456653268481792417215898867480390212218931851303031623244608171182650158539968149669428592640 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-157346389870291805130523675577516636034573003529405165505643925935014246048421625756230703544419590482883912531286292126738127063828100104 : Int) * 3805883847309317101767348322957980847054713003446398205470403524289950604842589253856110536260680035473838084713754821056658600742834786378049088013606311690240 - (1416340810844257658732111564868610451935046526892870835316007931730738816701107893439492433466506671700946644042830418871466625953326329422069272291 : Int) * 747916791188634981682552365402236341138534517114086965349955461126669101714167153357575357194231707729214291527120066331278996374347016085) * (41864722320402488119440831552537789317601843037910380260174438767189456653268481792417215898867480390212218931851303031623244608171182650158539968149669428592640 : Int) = (-8807480989403018540379839816525449731544450047210865555291158161157077422565919250984942895256819341500808928028858425055156512092683750492911490155713681433537 : Int) * 747916791188634981682552365402236341138534517114086965349955461126669101714167153357575357194231707729214291527120066331278996374347016085 * 3805883847309317101767348322957980847054713003446398205470403524289950604842589253856110536260680035473838084713754821056658600742834786378049088013606311690240 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082F03LogY) * q11EdgeS005G028082F03LogP6) / ((1 : Rat) - (q11EdgeS005G028082F03LogY ^ 2))))) = N3.frac (-8807480989403018540379839816525449731544450047210865555291158161157077422565919250984942895256819341500808928028858425055156512092683750492911490155713681433537) (41864722320402488119440831552537789317601843037910380260174438767189456653268481792417215898867480390212218931851303031623244608171182650158539968149669428592640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G028082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (41864722320402488119440831552537789317601843037910380260174438767189456653268481792417215898867480390212218931851303031623244608171182650158539968149669428592640 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (3992531044044731914466937213186053210983452132979429269807285191267915406538818530313226308714626349469396489319925597345661602799528374687055584731070464000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-8807480989403018540379839816525449731544450047210865555291158161157077422565919250984942895256819341500808928028858425055156512092683750492911490155713681433537 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 41864722320402488119440831552537789317601843037910380260174438767189456653268481792417215898867480390212218931851303031623244608171182650158539968149669428592640) * (3992531044044731914466937213186053210983452132979429269807285191267915406538818530313226308714626349469396489319925597345661602799528374687055584731070464000000000000000000000 : Int) = (10229699704727646394055752958443523770428954423430335260588449148243058825375376303758099434496247524892707828187823904999136660483473629566566640795574374608361628690632397327 : Int) * 41864722320402488119440831552537789317601843037910380260174438767189456653268481792417215898867480390212218931851303031623244608171182650158539968149669428592640 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082F03LogY) * q11EdgeS005G028082F03LogP6) / ((1 : Rat) - (q11EdgeS005G028082F03LogY ^ 2))))) + ((q11EdgeS005G028082F03LogK : Rat) * L2.lo)) = N3.frac (10229699704727646394055752958443523770428954423430335260588449148243058825375376303758099434496247524892707828187823904999136660483473629566566640795574374608361628690632397327) (3992531044044731914466937213186053210983452132979429269807285191267915406538818530313226308714626349469396489319925597345661602799528374687055584731070464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (747916791188634981682552365402236341138534517114086965349955461126669101714167153357575357194231707729214291527120066331278996374347016085 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3805883847309317101767348322957980847054713003446398205470403524289950604842589253856110536260680035473838084713754821056658600742834786378049088013606311690240 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (8372944464080497623888166310507557863520368607582076052034887753437891330653696358483443179773496078042443786370260606324648921634236530031707993629933885718528 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-157346389870291805130523675577516636034573003529405165505643925935014246048421625756230703544419590482883912531286292126738127063828100104 : Int) * 3805883847309317101767348322957980847054713003446398205470403524289950604842589253856110536260680035473838084713754821056658600742834786378049088013606311690240 + (1416340810844257658732111564868610451935046526892870835316007931730738816701107893439492433466506671700946644042830418871466625953326329422069272291 : Int) * 747916791188634981682552365402236341138534517114086965349955461126669101714167153357575357194231707729214291527120066331278996374347016085) * (8372944464080497623888166310507557863520368607582076052034887753437891330653696358483443179773496078042443786370260606324648921634236530031707993629933885718528 : Int) = (-1761496197874371808508253229606668655423468123453658906339903000556025049613568599403503704320230101592909156250287519777242848575502296944387662181685631488627 : Int) * 747916791188634981682552365402236341138534517114086965349955461126669101714167153357575357194231707729214291527120066331278996374347016085 * 3805883847309317101767348322957980847054713003446398205470403524289950604842589253856110536260680035473838084713754821056658600742834786378049088013606311690240 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082F03LogY) * q11EdgeS005G028082F03LogP6) / ((1 : Rat) - (q11EdgeS005G028082F03LogY ^ 2))))) = N3.frac (-1761496197874371808508253229606668655423468123453658906339903000556025049613568599403503704320230101592909156250287519777242848575502296944387662181685631488627) (8372944464080497623888166310507557863520368607582076052034887753437891330653696358483443179773496078042443786370260606324648921634236530031707993629933885718528) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8372944464080497623888166310507557863520368607582076052034887753437891330653696358483443179773496078042443786370260606324648921634236530031707993629933885718528 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (890908604845 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (5980674617200355445634404507505398473943120433987197180024919823884208093324068827488173699838211484316031275978757575946177801167311807165505709735667061227520 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-1761496197874371808508253229606668655423468123453658906339903000556025049613568599403503704320230101592909156250287519777242848575502296944387662181685631488627 : Int) * 890908604845 + (1 : Int) * 8372944464080497623888166310507557863520368607582076052034887753437891330653696358483443179773496078042443786370260606324648921634236530031707993629933885718528) * (5980674617200355445634404507505398473943120433987197180024919823884208093324068827488173699838211484316031275978757575946177801167311807165505709735667061227520 : Int) = (-1258211569903552571722051745697977373509972969614361320691512168648818271041916471941680869300830971302941525181527324850630553970409414864215204497900293473289 : Int) * 8372944464080497623888166310507557863520368607582076052034887753437891330653696358483443179773496078042443786370260606324648921634236530031707993629933885718528 * 890908604845 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082F03LogY) * q11EdgeS005G028082F03LogP6) / ((1 : Rat) - (q11EdgeS005G028082F03LogY ^ 2))))) + ((q11EdgeS005G028082F03LogUp - q11EdgeS005G028082F03LogDown) / q11EdgeS005G028082F03LogDown)) = N3.frac (-1258211569903552571722051745697977373509972969614361320691512168648818271041916471941680869300830971302941525181527324850630553970409414864215204497900293473289) (5980674617200355445634404507505398473943120433987197180024919823884208093324068827488173699838211484316031275978757575946177801167311807165505709735667061227520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G028082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5980674617200355445634404507505398473943120433987197180024919823884208093324068827488173699838211484316031275978757575946177801167311807165505709735667061227520 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (570361577720675987780991030455150458711921733282775609972469313038273629505545504330460901244946621352770927045703656763665943257075482098150797818724352000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-1258211569903552571722051745697977373509972969614361320691512168648818271041916471941680869300830971302941525181527324850630553970409414864215204497900293473289 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 5980674617200355445634404507505398473943120433987197180024919823884208093324068827488173699838211484316031275978757575946177801167311807165505709735667061227520) * (570361577720675987780991030455150458711921733282775609972469313038273629505545504330460901244946621352770927045703656763665943257075482098150797818724352000000000000000000000 : Int) = (1461385672105014201456165158782005063199527137227049687655161679042381934507660287221587908104861789651173825289213908914093817834287527691075731774625755201265092461881422919 : Int) * 5980674617200355445634404507505398473943120433987197180024919823884208093324068827488173699838211484316031275978757575946177801167311807165505709735667061227520 * 125000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082F03LogY) * q11EdgeS005G028082F03LogP6) / ((1 : Rat) - (q11EdgeS005G028082F03LogY ^ 2))))) + ((q11EdgeS005G028082F03LogUp - q11EdgeS005G028082F03LogDown) / q11EdgeS005G028082F03LogDown)) + ((q11EdgeS005G028082F03LogK : Rat) * L2.hi)) = N3.frac (1461385672105014201456165158782005063199527137227049687655161679042381934507660287221587908104861789651173825289213908914093817834287527691075731774625755201265092461881422919) (570361577720675987780991030455150458711921733282775609972469313038273629505545504330460901244946621352770927045703656763665943257075482098150797818724352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3992531044044731914466937213186053210983452132979429269807285191267915406538818530313226308714626349469396489319925597345661602799528374687055584731070464000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2817178789575 : Int) * 3992531044044731914466937213186053210983452132979429269807285191267915406538818530313226308714626349469396489319925597345661602799528374687055584731070464000000000000000000000 ≤ (10229699704727646394055752958443523770428954423430335260588449148243058825375376303758099434496247524892707828187823904999136660483473629566566640795574374608361628690632397327 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (10229699704727646394055752958443523770428954423430335260588449148243058825375376303758099434496247524892707828187823904999136660483473629566566640795574374608361628690632397327 : Int) * 1099511627776 < ((2817178789575 : Int)+1) * 3992531044044731914466937213186053210983452132979429269807285191267915406538818530313226308714626349469396489319925597345661602799528374687055584731070464000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082F03LogY) * q11EdgeS005G028082F03LogP6) / ((1 : Rat) - (q11EdgeS005G028082F03LogY ^ 2))))) + ((q11EdgeS005G028082F03LogK : Rat) * L2.lo))) = N3.frac (2817178789575) 1099511627776 := root129_rdn_cert (2817178789575 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (570361577720675987780991030455150458711921733282775609972469313038273629505545504330460901244946621352770927045703656763665943257075482098150797818724352000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2817178789578 : Int)-1) * 570361577720675987780991030455150458711921733282775609972469313038273629505545504330460901244946621352770927045703656763665943257075482098150797818724352000000000000000000000 < (1461385672105014201456165158782005063199527137227049687655161679042381934507660287221587908104861789651173825289213908914093817834287527691075731774625755201265092461881422919 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (1461385672105014201456165158782005063199527137227049687655161679042381934507660287221587908104861789651173825289213908914093817834287527691075731774625755201265092461881422919 : Int) * 1099511627776 ≤ (2817178789578 : Int) * 570361577720675987780991030455150458711921733282775609972469313038273629505545504330460901244946621352770927045703656763665943257075482098150797818724352000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082F03LogY) * q11EdgeS005G028082F03LogP6) / ((1 : Rat) - (q11EdgeS005G028082F03LogY ^ 2))))) + ((q11EdgeS005G028082F03LogUp - q11EdgeS005G028082F03LogDown) / q11EdgeS005G028082F03LogDown)) + ((q11EdgeS005G028082F03LogK : Rat) * L2.hi))) = N3.frac (2817178789578) 1099511627776 := root129_rup_cert (2817178789578 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G028082F03LogPositive.lo = N3.frac (2817178789575) (1099511627776) := by simp only [q11EdgeS005G028082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G028082F03LogPositive.hi = N3.frac (1408589394789) (549755813888) := by simp only [q11EdgeS005G028082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2817178789575 : Int) * 1099511627776 = (2817178789575 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082F03LogY) * q11EdgeS005G028082F03LogP6) / ((1 : Rat) - (q11EdgeS005G028082F03LogY ^ 2))))) + ((q11EdgeS005G028082F03LogK : Rat) * L2.lo))) = q11EdgeS005G028082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2817178789578 : Int) * 549755813888 = (1408589394789 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G028082F03LogY * q11EdgeS005G028082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082F03LogY) * q11EdgeS005G028082F03LogP6) / ((1 : Rat) - (q11EdgeS005G028082F03LogY ^ 2))))) + ((q11EdgeS005G028082F03LogUp - q11EdgeS005G028082F03LogDown) / q11EdgeS005G028082F03LogDown)) + ((q11EdgeS005G028082F03LogK : Rat) * L2.hi))) = q11EdgeS005G028082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G028082F03LogValue : QI := ⟨((2817178789575 : Rat) / 1099511627776), ((1408589394789 : Rat) / 549755813888)⟩
theorem q11EdgeS005G028082F03LogValue_exact : logI q11EdgeS005G028082F03LogArgument = q11EdgeS005G028082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G028082F03LogArgument q11EdgeS005G028082F03LogK q11EdgeS005G028082F03LogPositive q11EdgeS005G028082F03LogValue q11EdgeS005G028082F03LogK_exact q11EdgeS005G028082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082F03LogArgument = N3.frac (3366276048493219380182239415642883804072622921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (259654837031674863180278301880710348025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 259654837031674863180278301880710348025000000 < (3366276048493219380182239415642883804072622921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G028082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082F03LogPositive.lo = N3.frac (2817178789575) (1099511627776) := by simp only [q11EdgeS005G028082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G028082F03LogPositive.hi = N3.frac (1408589394789) (549755813888) := by simp only [q11EdgeS005G028082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G028082F03LogValue.lo = N3.frac (2817178789575) (1099511627776) := by simp only [q11EdgeS005G028082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G028082F03LogValue.hi = N3.frac (1408589394789) (549755813888) := by simp only [q11EdgeS005G028082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2817178789575 : Int) * 1099511627776 = (2817178789575 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G028082F03LogPositive.lo = q11EdgeS005G028082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1408589394789 : Int) * 549755813888 = (1408589394789 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G028082F03LogPositive.hi = q11EdgeS005G028082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G028082F03AtanMagnitude : Rat := ((57173787028892984642589 : Rat) / 9870872568725000000000)
def q11EdgeS005G028082F03AtanReduced : Rat := ((9870872568725000000000 : Rat) / 57173787028892984642589)
def q11EdgeS005G028082F03AtanRatio : Rat := ((-17690296753992984642589 : Rat) / 238566020684296938570356)
def q11EdgeS005G028082F03AtanDown : Rat := ((-81531673807 : Rat) / 1099511627776)
def q11EdgeS005G028082F03AtanUp : Rat := ((-40765836903 : Rat) / 549755813888)
def q11EdgeS005G028082F03AtanIndex : Nat := 1
theorem q11EdgeS005G028082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G028082F03AtanArgument = q11EdgeS005G028082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G028082F03AtanArgument = N3.frac (57173787028892984642589) (9870872568725000000000) := by simp only [q11EdgeS005G028082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 9870872568725000000000 ≤ (57173787028892984642589 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G028082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G028082F03AtanMagnitude = N3.frac (57173787028892984642589) (9870872568725000000000) := by simp only [q11EdgeS005G028082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (57173787028892984642589 : Int) * 9870872568725000000000 = (57173787028892984642589 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G028082F03AtanArgument = q11EdgeS005G028082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G028082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G028082F03AtanMagnitude = q11EdgeS005G028082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G028082F03AtanMagnitude = N3.frac (57173787028892984642589) (9870872568725000000000) := by simp only [q11EdgeS005G028082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 9870872568725000000000 < (57173787028892984642589 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G028082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (57173787028892984642589 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (57173787028892984642589 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 9870872568725000000000 * (57173787028892984642589 : Int) = (9870872568725000000000 : Int) * 1 * (57173787028892984642589 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G028082F03AtanMagnitude) = N3.frac (9870872568725000000000) (57173787028892984642589) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G028082F03AtanReduced = N3.frac (9870872568725000000000) (57173787028892984642589) := by simp only [q11EdgeS005G028082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (57173787028892984642589 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (57173787028892984642589 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9870872568725000000000 : Int) * 57173787028892984642589 = (9870872568725000000000 : Int) * 57173787028892984642589 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G028082F03AtanMagnitude) = q11EdgeS005G028082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G028082F03AtanIndex_exact : atIdx q11EdgeS005G028082F03AtanReduced = q11EdgeS005G028082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G028082F03AtanReduced = N3.frac (9870872568725000000000) (57173787028892984642589) := by simp only [q11EdgeS005G028082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (57173787028892984642589 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 57173787028892984642589 ≤ (9870872568725000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G028082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (57173787028892984642589 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (9870872568725000000000 : Int) * 8 < (3 : Int) * 57173787028892984642589 := by decide +kernel
  have hBridge25 : q11EdgeS005G028082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G028082F03AtanIndex]
theorem q11EdgeS005G028082F03AtanRatio_exact : (q11EdgeS005G028082F03AtanReduced - (q11EdgeS005G028082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G028082F03AtanReduced * ((q11EdgeS005G028082F03AtanIndex : Rat) / 4)) = q11EdgeS005G028082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G028082F03AtanReduced = N3.frac (9870872568725000000000) (57173787028892984642589) := by simp only [q11EdgeS005G028082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G028082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G028082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G028082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G028082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (57173787028892984642589 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (228695148115571938570356 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((9870872568725000000000 : Int) * 4 - (1 : Int) * 57173787028892984642589) * (228695148115571938570356 : Int) = (-17690296753992984642589 : Int) * 57173787028892984642589 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G028082F03AtanReduced - ((q11EdgeS005G028082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-17690296753992984642589) (228695148115571938570356) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (57173787028892984642589 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (57173787028892984642589 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9870872568725000000000 : Int) * (1 : Int) * (57173787028892984642589 : Int) = (2467718142181250000000 : Int) * 57173787028892984642589 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082F03AtanReduced * ((q11EdgeS005G028082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (2467718142181250000000) (57173787028892984642589) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (57173787028892984642589 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (57173787028892984642589 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 57173787028892984642589 + (2467718142181250000000 : Int) * 1) * (57173787028892984642589 : Int) = (59641505171074234642589 : Int) * 1 * 57173787028892984642589 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G028082F03AtanReduced * ((q11EdgeS005G028082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (59641505171074234642589) (57173787028892984642589) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (228695148115571938570356 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (57173787028892984642589 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (238566020684296938570356 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (59641505171074234642589 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-17690296753992984642589 : Int) * 57173787028892984642589 * (238566020684296938570356 : Int) = (-17690296753992984642589 : Int) * 228695148115571938570356 * (59641505171074234642589 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G028082F03AtanReduced - ((q11EdgeS005G028082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G028082F03AtanReduced * ((q11EdgeS005G028082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-17690296753992984642589) (238566020684296938570356) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G028082F03AtanRatio = N3.frac (-17690296753992984642589) (238566020684296938570356) := by simp only [q11EdgeS005G028082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (238566020684296938570356 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (238566020684296938570356 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-17690296753992984642589 : Int) * 238566020684296938570356 = (-17690296753992984642589 : Int) * 238566020684296938570356 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G028082F03AtanReduced - ((q11EdgeS005G028082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G028082F03AtanReduced * ((q11EdgeS005G028082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G028082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G028082F03AtanDown_exact : rdn q11EdgeS005G028082F03AtanRatio = q11EdgeS005G028082F03AtanDown := by
  have hBridge1 : q11EdgeS005G028082F03AtanRatio = N3.frac (-17690296753992984642589) (238566020684296938570356) := by simp only [q11EdgeS005G028082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (238566020684296938570356 : Nat) := by decide +kernel
  have hInt3 : (-81531673807 : Int) * 238566020684296938570356 ≤ (-17690296753992984642589 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-17690296753992984642589 : Int) * 1099511627776 < ((-81531673807 : Int)+1) * 238566020684296938570356 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G028082F03AtanRatio) = N3.frac (-81531673807) 1099511627776 := root129_rdn_cert (-81531673807 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G028082F03AtanDown = N3.frac (-81531673807) (1099511627776) := by simp only [q11EdgeS005G028082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-81531673807 : Int) * 1099511627776 = (-81531673807 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G028082F03AtanRatio) = q11EdgeS005G028082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G028082F03AtanUp_exact : rup q11EdgeS005G028082F03AtanRatio = q11EdgeS005G028082F03AtanUp := by
  have hBridge1 : q11EdgeS005G028082F03AtanRatio = N3.frac (-17690296753992984642589) (238566020684296938570356) := by simp only [q11EdgeS005G028082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (238566020684296938570356 : Nat) := by decide +kernel
  have hInt3 : ((-81531673806 : Int)-1) * 238566020684296938570356 < (-17690296753992984642589 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-17690296753992984642589 : Int) * 1099511627776 ≤ (-81531673806 : Int) * 238566020684296938570356 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G028082F03AtanRatio) = N3.frac (-81531673806) 1099511627776 := root129_rup_cert (-81531673806 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G028082F03AtanUp = N3.frac (-40765836903) (549755813888) := by simp only [q11EdgeS005G028082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-81531673806 : Int) * 549755813888 = (-40765836903 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G028082F03AtanRatio) = q11EdgeS005G028082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G028082F03AtanH0 : Rat := ((8931150118816260378347265496554863577079114699081257999847881507615510954474080244290406001926440798521021504084736274583333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G028082F03AtanH1 : Rat := ((2458957598191992369385532319030374047529697423619487150155291884608537772072913113934469661105485243 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G028082F03AtanH2 : Rat := ((1219636463051295521843312852093966683987702621269984078263154246315893242213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G028082F03AtanH3 : Rat := ((144072656219999250385978791927905165266687621754239 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G028082F03AtanH4 : Rat := ((13238357291256981472908695 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G028082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G028082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G028082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G028082F03AtanP1 : Rat := ((6647413833771049873249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G028082F03AtanP2 : Rat := ((44188110677410727076331116413871298965816001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G028082F03AtanP3 : Rat := ((293736658205226304926721434777619465485914007673133245354906057249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G028082F03AtanP4 : Rat := ((1952589125239099905343088695121464100199545750619723203435668521626080858879143787632001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G028082F03AtanP5 : Rat := ((12979667962785305740769622171729976511110928182104079931772050195468406009815110150712366634533133144906241249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G028082F03AtanP6 : Rat := ((86281224373573941927846014530961476627945880695134032399189315493645639895282077116316111302194948344894130584308595482030465448001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G028082F03AtanH6_exact : hsum (-q11EdgeS005G028082F03AtanDown ^ 2) 6 0 = q11EdgeS005G028082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G028082F03AtanDown = N3.frac (-81531673807) (1099511627776) := by simp only [q11EdgeS005G028082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81531673807 : Int) * (-81531673807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6647413833771049873249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082F03AtanDown * q11EdgeS005G028082F03AtanDown) = N3.frac (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F03AtanDown ^ 2) = (q11EdgeS005G028082F03AtanDown * q11EdgeS005G028082F03AtanDown) := pow_two q11EdgeS005G028082F03AtanDown
  have hBridge8 : (q11EdgeS005G028082F03AtanDown ^ 2) = N3.frac (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F03AtanDown ^ 2)) = N3.frac (-6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G028082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G028082F03AtanH5_exact : hsum (-q11EdgeS005G028082F03AtanDown ^ 2) 5 1 = q11EdgeS005G028082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G028082F03AtanDown = N3.frac (-81531673807) (1099511627776) := by simp only [q11EdgeS005G028082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81531673807 : Int) * (-81531673807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6647413833771049873249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082F03AtanDown * q11EdgeS005G028082F03AtanDown) = N3.frac (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F03AtanDown ^ 2) = (q11EdgeS005G028082F03AtanDown * q11EdgeS005G028082F03AtanDown) := pow_two q11EdgeS005G028082F03AtanDown
  have hBridge8 : (q11EdgeS005G028082F03AtanDown ^ 2) = N3.frac (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F03AtanDown ^ 2)) = N3.frac (-6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-6647413833771049873249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G028082F03AtanDown ^ 2)) * q11EdgeS005G028082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G028082F03AtanDown ^ 2)) * q11EdgeS005G028082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G028082F03AtanDown ^ 2)) * q11EdgeS005G028082F03AtanH6)) = q11EdgeS005G028082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082F03AtanDown ^ 2) 5 0 q11EdgeS005G028082F03AtanH6 q11EdgeS005G028082F03AtanH5 q11EdgeS005G028082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_665d4a473fb10275 : q11EdgeS005G028082F03AtanH4 = N3.frac (13238357291256981472908695) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G028082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F03AtanH4_exact : hsum (-q11EdgeS005G028082F03AtanDown ^ 2) 4 2 = q11EdgeS005G028082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G028082F03AtanDown = N3.frac (-81531673807) (1099511627776) := by simp only [q11EdgeS005G028082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81531673807 : Int) * (-81531673807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6647413833771049873249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082F03AtanDown * q11EdgeS005G028082F03AtanDown) = N3.frac (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F03AtanDown ^ 2) = (q11EdgeS005G028082F03AtanDown * q11EdgeS005G028082F03AtanDown) := pow_two q11EdgeS005G028082F03AtanDown
  have hBridge8 : (q11EdgeS005G028082F03AtanDown ^ 2) = N3.frac (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F03AtanDown ^ 2)) = N3.frac (-6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F03AtanH4 = N3.frac (13238357291256981472908695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_665d4a473fb10275
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6647413833771049873249 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6647413833771049873249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G028082F03AtanDown ^ 2)) * q11EdgeS005G028082F03AtanH5) = N3.frac (-6647413833771049873249) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6647413833771049873249 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13238357291256981472908695 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G028082F03AtanDown ^ 2)) * q11EdgeS005G028082F03AtanH5)) = N3.frac (13238357291256981472908695) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13238357291256981472908695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13238357291256981472908695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G028082F03AtanDown ^ 2)) * q11EdgeS005G028082F03AtanH5)) = q11EdgeS005G028082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082F03AtanDown ^ 2) 4 1 q11EdgeS005G028082F03AtanH5 q11EdgeS005G028082F03AtanH4 q11EdgeS005G028082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2e00e57f059f3b1c : q11EdgeS005G028082F03AtanH3 = N3.frac (144072656219999250385978791927905165266687621754239) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G028082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F03AtanH3_exact : hsum (-q11EdgeS005G028082F03AtanDown ^ 2) 3 3 = q11EdgeS005G028082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G028082F03AtanDown = N3.frac (-81531673807) (1099511627776) := by simp only [q11EdgeS005G028082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81531673807 : Int) * (-81531673807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6647413833771049873249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082F03AtanDown * q11EdgeS005G028082F03AtanDown) = N3.frac (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F03AtanDown ^ 2) = (q11EdgeS005G028082F03AtanDown * q11EdgeS005G028082F03AtanDown) := pow_two q11EdgeS005G028082F03AtanDown
  have hBridge8 : (q11EdgeS005G028082F03AtanDown ^ 2) = N3.frac (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F03AtanDown ^ 2)) = N3.frac (-6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F03AtanH3 = N3.frac (144072656219999250385978791927905165266687621754239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2e00e57f059f3b1c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082F03AtanH4 = N3.frac (13238357291256981472908695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_665d4a473fb10275
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6647413833771049873249 : Int) * (13238357291256981472908695 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-88000839394305502312286644429550525607100000055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082F03AtanDown ^ 2)) * q11EdgeS005G028082F03AtanH4) = N3.frac (-88000839394305502312286644429550525607100000055) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-88000839394305502312286644429550525607100000055 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144072656219999250385978791927905165266687621754239 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G028082F03AtanDown ^ 2)) * q11EdgeS005G028082F03AtanH4)) = N3.frac (144072656219999250385978791927905165266687621754239) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144072656219999250385978791927905165266687621754239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144072656219999250385978791927905165266687621754239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G028082F03AtanDown ^ 2)) * q11EdgeS005G028082F03AtanH4)) = q11EdgeS005G028082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082F03AtanDown ^ 2) 3 2 q11EdgeS005G028082F03AtanH4 q11EdgeS005G028082F03AtanH3 q11EdgeS005G028082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d5a42457d495c5ce : q11EdgeS005G028082F03AtanH2 = N3.frac (1219636463051295521843312852093966683987702621269984078263154246315893242213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G028082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F03AtanH2_exact : hsum (-q11EdgeS005G028082F03AtanDown ^ 2) 2 4 = q11EdgeS005G028082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G028082F03AtanDown = N3.frac (-81531673807) (1099511627776) := by simp only [q11EdgeS005G028082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81531673807 : Int) * (-81531673807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6647413833771049873249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082F03AtanDown * q11EdgeS005G028082F03AtanDown) = N3.frac (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F03AtanDown ^ 2) = (q11EdgeS005G028082F03AtanDown * q11EdgeS005G028082F03AtanDown) := pow_two q11EdgeS005G028082F03AtanDown
  have hBridge8 : (q11EdgeS005G028082F03AtanDown ^ 2) = N3.frac (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F03AtanDown ^ 2)) = N3.frac (-6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F03AtanH2 = N3.frac (1219636463051295521843312852093966683987702621269984078263154246315893242213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d5a42457d495c5ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082F03AtanH3 = N3.frac (144072656219999250385978791927905165266687621754239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2e00e57f059f3b1c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6647413833771049873249 : Int) * (144072656219999250385978791927905165266687621754239 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-957710568024963711582463184175169496148743852963971943023770235978452511 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082F03AtanDown ^ 2)) * q11EdgeS005G028082F03AtanH3) = N3.frac (-957710568024963711582463184175169496148743852963971943023770235978452511) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-957710568024963711582463184175169496148743852963971943023770235978452511 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219636463051295521843312852093966683987702621269984078263154246315893242213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G028082F03AtanDown ^ 2)) * q11EdgeS005G028082F03AtanH3)) = N3.frac (1219636463051295521843312852093966683987702621269984078263154246315893242213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219636463051295521843312852093966683987702621269984078263154246315893242213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219636463051295521843312852093966683987702621269984078263154246315893242213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G028082F03AtanDown ^ 2)) * q11EdgeS005G028082F03AtanH3)) = q11EdgeS005G028082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082F03AtanDown ^ 2) 2 3 q11EdgeS005G028082F03AtanH3 q11EdgeS005G028082F03AtanH2 q11EdgeS005G028082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6a39621f8f80da3a : q11EdgeS005G028082F03AtanH1 = N3.frac (2458957598191992369385532319030374047529697423619487150155291884608537772072913113934469661105485243) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G028082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F03AtanH1_exact : hsum (-q11EdgeS005G028082F03AtanDown ^ 2) 1 5 = q11EdgeS005G028082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G028082F03AtanDown = N3.frac (-81531673807) (1099511627776) := by simp only [q11EdgeS005G028082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81531673807 : Int) * (-81531673807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6647413833771049873249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082F03AtanDown * q11EdgeS005G028082F03AtanDown) = N3.frac (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F03AtanDown ^ 2) = (q11EdgeS005G028082F03AtanDown * q11EdgeS005G028082F03AtanDown) := pow_two q11EdgeS005G028082F03AtanDown
  have hBridge8 : (q11EdgeS005G028082F03AtanDown ^ 2) = N3.frac (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F03AtanDown ^ 2)) = N3.frac (-6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F03AtanH1 = N3.frac (2458957598191992369385532319030374047529697423619487150155291884608537772072913113934469661105485243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6a39621f8f80da3a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082F03AtanH2 = N3.frac (1219636463051295521843312852093966683987702621269984078263154246315893242213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d5a42457d495c5ce
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6647413833771049873249 : Int) * (1219636463051295521843312852093966683987702621269984078263154246315893242213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-8107428296658775780717751595458644836426299702446799133541172426126011203726721342051549306260037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082F03AtanDown ^ 2)) * q11EdgeS005G028082F03AtanH2) = N3.frac (-8107428296658775780717751595458644836426299702446799133541172426126011203726721342051549306260037) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-8107428296658775780717751595458644836426299702446799133541172426126011203726721342051549306260037 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2458957598191992369385532319030374047529697423619487150155291884608537772072913113934469661105485243 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G028082F03AtanDown ^ 2)) * q11EdgeS005G028082F03AtanH2)) = N3.frac (2458957598191992369385532319030374047529697423619487150155291884608537772072913113934469661105485243) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2458957598191992369385532319030374047529697423619487150155291884608537772072913113934469661105485243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2458957598191992369385532319030374047529697423619487150155291884608537772072913113934469661105485243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G028082F03AtanDown ^ 2)) * q11EdgeS005G028082F03AtanH2)) = q11EdgeS005G028082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082F03AtanDown ^ 2) 1 4 q11EdgeS005G028082F03AtanH2 q11EdgeS005G028082F03AtanH1 q11EdgeS005G028082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ae7d2686ef45140b : q11EdgeS005G028082F03AtanH0 = N3.frac (8931150118816260378347265496554863577079114699081257999847881507615510954474080244290406001926440798521021504084736274583333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G028082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F03AtanH0_exact : hsum (-q11EdgeS005G028082F03AtanDown ^ 2) 0 6 = q11EdgeS005G028082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G028082F03AtanDown = N3.frac (-81531673807) (1099511627776) := by simp only [q11EdgeS005G028082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81531673807 : Int) * (-81531673807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6647413833771049873249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082F03AtanDown * q11EdgeS005G028082F03AtanDown) = N3.frac (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F03AtanDown ^ 2) = (q11EdgeS005G028082F03AtanDown * q11EdgeS005G028082F03AtanDown) := pow_two q11EdgeS005G028082F03AtanDown
  have hBridge8 : (q11EdgeS005G028082F03AtanDown ^ 2) = N3.frac (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F03AtanDown ^ 2)) = N3.frac (-6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F03AtanH0 = N3.frac (8931150118816260378347265496554863577079114699081257999847881507615510954474080244290406001926440798521021504084736274583333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ae7d2686ef45140b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082F03AtanH1 = N3.frac (2458957598191992369385532319030374047529697423619487150155291884608537772072913113934469661105485243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6a39621f8f80da3a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6647413833771049873249 : Int) * (2458957598191992369385532319030374047529697423619487150155291884608537772072913113934469661105485243 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-16345708754877884810494434435572567473315873072001472110353162797833055814274495101315147189236787404382986800833789964507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082F03AtanDown ^ 2)) * q11EdgeS005G028082F03AtanH1) = N3.frac (-16345708754877884810494434435572567473315873072001472110353162797833055814274495101315147189236787404382986800833789964507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-16345708754877884810494434435572567473315873072001472110353162797833055814274495101315147189236787404382986800833789964507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8931150118816260378347265496554863577079114699081257999847881507615510954474080244290406001926440798521021504084736274583333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G028082F03AtanDown ^ 2)) * q11EdgeS005G028082F03AtanH1)) = N3.frac (8931150118816260378347265496554863577079114699081257999847881507615510954474080244290406001926440798521021504084736274583333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8931150118816260378347265496554863577079114699081257999847881507615510954474080244290406001926440798521021504084736274583333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8931150118816260378347265496554863577079114699081257999847881507615510954474080244290406001926440798521021504084736274583333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G028082F03AtanDown ^ 2)) * q11EdgeS005G028082F03AtanH1)) = q11EdgeS005G028082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082F03AtanDown ^ 2) 0 5 q11EdgeS005G028082F03AtanH1 q11EdgeS005G028082F03AtanH0 q11EdgeS005G028082F03AtanH1_exact hBridge33
theorem q11EdgeS005G028082F03AtanP0_exact : (q11EdgeS005G028082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G028082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G028082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G028082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8350a3a57b16d117 : q11EdgeS005G028082F03AtanP1 = N3.frac (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G028082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F03AtanP1_exact : (q11EdgeS005G028082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G028082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G028082F03AtanP1 = N3.frac (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8350a3a57b16d117
  have hBridge2 : q11EdgeS005G028082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F03AtanDown = N3.frac (-81531673807) (1099511627776) := by simp only [q11EdgeS005G028082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-81531673807 : Int) * (-81531673807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6647413833771049873249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082F03AtanDown * q11EdgeS005G028082F03AtanDown) = N3.frac (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F03AtanDown ^ 2) = (q11EdgeS005G028082F03AtanDown * q11EdgeS005G028082F03AtanDown) := pow_two q11EdgeS005G028082F03AtanDown
  have hBridge10 : (q11EdgeS005G028082F03AtanDown ^ 2) = N3.frac (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6647413833771049873249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6647413833771049873249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082F03AtanP0 * (q11EdgeS005G028082F03AtanDown ^ 2)) = N3.frac (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6647413833771049873249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6647413833771049873249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082F03AtanP0 * (q11EdgeS005G028082F03AtanDown ^ 2)) = q11EdgeS005G028082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F03AtanDown ^ 2) 0 q11EdgeS005G028082F03AtanP0 q11EdgeS005G028082F03AtanP1 q11EdgeS005G028082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_233f521db8520bff : q11EdgeS005G028082F03AtanP2 = N3.frac (44188110677410727076331116413871298965816001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G028082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F03AtanP2_exact : (q11EdgeS005G028082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G028082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G028082F03AtanP2 = N3.frac (44188110677410727076331116413871298965816001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_233f521db8520bff
  have hBridge2 : q11EdgeS005G028082F03AtanP1 = N3.frac (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8350a3a57b16d117
  have hBridge3 : q11EdgeS005G028082F03AtanDown = N3.frac (-81531673807) (1099511627776) := by simp only [q11EdgeS005G028082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-81531673807 : Int) * (-81531673807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6647413833771049873249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082F03AtanDown * q11EdgeS005G028082F03AtanDown) = N3.frac (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F03AtanDown ^ 2) = (q11EdgeS005G028082F03AtanDown * q11EdgeS005G028082F03AtanDown) := pow_two q11EdgeS005G028082F03AtanDown
  have hBridge10 : (q11EdgeS005G028082F03AtanDown ^ 2) = N3.frac (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6647413833771049873249 : Int) * (6647413833771049873249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (44188110677410727076331116413871298965816001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082F03AtanP1 * (q11EdgeS005G028082F03AtanDown ^ 2)) = N3.frac (44188110677410727076331116413871298965816001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44188110677410727076331116413871298965816001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (44188110677410727076331116413871298965816001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082F03AtanP1 * (q11EdgeS005G028082F03AtanDown ^ 2)) = q11EdgeS005G028082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F03AtanDown ^ 2) 1 q11EdgeS005G028082F03AtanP1 q11EdgeS005G028082F03AtanP2 q11EdgeS005G028082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e71b7ac1d821a7bc : q11EdgeS005G028082F03AtanP3 = N3.frac (293736658205226304926721434777619465485914007673133245354906057249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G028082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F03AtanP3_exact : (q11EdgeS005G028082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G028082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G028082F03AtanP3 = N3.frac (293736658205226304926721434777619465485914007673133245354906057249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e71b7ac1d821a7bc
  have hBridge2 : q11EdgeS005G028082F03AtanP2 = N3.frac (44188110677410727076331116413871298965816001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_233f521db8520bff
  have hBridge3 : q11EdgeS005G028082F03AtanDown = N3.frac (-81531673807) (1099511627776) := by simp only [q11EdgeS005G028082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-81531673807 : Int) * (-81531673807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6647413833771049873249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082F03AtanDown * q11EdgeS005G028082F03AtanDown) = N3.frac (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F03AtanDown ^ 2) = (q11EdgeS005G028082F03AtanDown * q11EdgeS005G028082F03AtanDown) := pow_two q11EdgeS005G028082F03AtanDown
  have hBridge10 : (q11EdgeS005G028082F03AtanDown ^ 2) = N3.frac (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44188110677410727076331116413871298965816001 : Int) * (6647413833771049873249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (293736658205226304926721434777619465485914007673133245354906057249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082F03AtanP2 * (q11EdgeS005G028082F03AtanDown ^ 2)) = N3.frac (293736658205226304926721434777619465485914007673133245354906057249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (293736658205226304926721434777619465485914007673133245354906057249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (293736658205226304926721434777619465485914007673133245354906057249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082F03AtanP2 * (q11EdgeS005G028082F03AtanDown ^ 2)) = q11EdgeS005G028082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F03AtanDown ^ 2) 2 q11EdgeS005G028082F03AtanP2 q11EdgeS005G028082F03AtanP3 q11EdgeS005G028082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9ec6035ec9104efa : q11EdgeS005G028082F03AtanP4 = N3.frac (1952589125239099905343088695121464100199545750619723203435668521626080858879143787632001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G028082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F03AtanP4_exact : (q11EdgeS005G028082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G028082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G028082F03AtanP4 = N3.frac (1952589125239099905343088695121464100199545750619723203435668521626080858879143787632001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9ec6035ec9104efa
  have hBridge2 : q11EdgeS005G028082F03AtanP3 = N3.frac (293736658205226304926721434777619465485914007673133245354906057249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e71b7ac1d821a7bc
  have hBridge3 : q11EdgeS005G028082F03AtanDown = N3.frac (-81531673807) (1099511627776) := by simp only [q11EdgeS005G028082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-81531673807 : Int) * (-81531673807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6647413833771049873249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082F03AtanDown * q11EdgeS005G028082F03AtanDown) = N3.frac (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F03AtanDown ^ 2) = (q11EdgeS005G028082F03AtanDown * q11EdgeS005G028082F03AtanDown) := pow_two q11EdgeS005G028082F03AtanDown
  have hBridge10 : (q11EdgeS005G028082F03AtanDown ^ 2) = N3.frac (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (293736658205226304926721434777619465485914007673133245354906057249 : Int) * (6647413833771049873249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1952589125239099905343088695121464100199545750619723203435668521626080858879143787632001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082F03AtanP3 * (q11EdgeS005G028082F03AtanDown ^ 2)) = N3.frac (1952589125239099905343088695121464100199545750619723203435668521626080858879143787632001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1952589125239099905343088695121464100199545750619723203435668521626080858879143787632001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1952589125239099905343088695121464100199545750619723203435668521626080858879143787632001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082F03AtanP3 * (q11EdgeS005G028082F03AtanDown ^ 2)) = q11EdgeS005G028082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F03AtanDown ^ 2) 3 q11EdgeS005G028082F03AtanP3 q11EdgeS005G028082F03AtanP4 q11EdgeS005G028082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e990aded1e178b21 : q11EdgeS005G028082F03AtanP5 = N3.frac (12979667962785305740769622171729976511110928182104079931772050195468406009815110150712366634533133144906241249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G028082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F03AtanP5_exact : (q11EdgeS005G028082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G028082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G028082F03AtanP5 = N3.frac (12979667962785305740769622171729976511110928182104079931772050195468406009815110150712366634533133144906241249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e990aded1e178b21
  have hBridge2 : q11EdgeS005G028082F03AtanP4 = N3.frac (1952589125239099905343088695121464100199545750619723203435668521626080858879143787632001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9ec6035ec9104efa
  have hBridge3 : q11EdgeS005G028082F03AtanDown = N3.frac (-81531673807) (1099511627776) := by simp only [q11EdgeS005G028082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-81531673807 : Int) * (-81531673807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6647413833771049873249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082F03AtanDown * q11EdgeS005G028082F03AtanDown) = N3.frac (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F03AtanDown ^ 2) = (q11EdgeS005G028082F03AtanDown * q11EdgeS005G028082F03AtanDown) := pow_two q11EdgeS005G028082F03AtanDown
  have hBridge10 : (q11EdgeS005G028082F03AtanDown ^ 2) = N3.frac (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1952589125239099905343088695121464100199545750619723203435668521626080858879143787632001 : Int) * (6647413833771049873249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (12979667962785305740769622171729976511110928182104079931772050195468406009815110150712366634533133144906241249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082F03AtanP4 * (q11EdgeS005G028082F03AtanDown ^ 2)) = N3.frac (12979667962785305740769622171729976511110928182104079931772050195468406009815110150712366634533133144906241249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12979667962785305740769622171729976511110928182104079931772050195468406009815110150712366634533133144906241249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (12979667962785305740769622171729976511110928182104079931772050195468406009815110150712366634533133144906241249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082F03AtanP4 * (q11EdgeS005G028082F03AtanDown ^ 2)) = q11EdgeS005G028082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F03AtanDown ^ 2) 4 q11EdgeS005G028082F03AtanP4 q11EdgeS005G028082F03AtanP5 q11EdgeS005G028082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1d64c349130e97b0 : q11EdgeS005G028082F03AtanP6 = N3.frac (86281224373573941927846014530961476627945880695134032399189315493645639895282077116316111302194948344894130584308595482030465448001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G028082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F03AtanP6_exact : (q11EdgeS005G028082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G028082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G028082F03AtanP6 = N3.frac (86281224373573941927846014530961476627945880695134032399189315493645639895282077116316111302194948344894130584308595482030465448001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1d64c349130e97b0
  have hBridge2 : q11EdgeS005G028082F03AtanP5 = N3.frac (12979667962785305740769622171729976511110928182104079931772050195468406009815110150712366634533133144906241249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e990aded1e178b21
  have hBridge3 : q11EdgeS005G028082F03AtanDown = N3.frac (-81531673807) (1099511627776) := by simp only [q11EdgeS005G028082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-81531673807 : Int) * (-81531673807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6647413833771049873249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082F03AtanDown * q11EdgeS005G028082F03AtanDown) = N3.frac (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F03AtanDown ^ 2) = (q11EdgeS005G028082F03AtanDown * q11EdgeS005G028082F03AtanDown) := pow_two q11EdgeS005G028082F03AtanDown
  have hBridge10 : (q11EdgeS005G028082F03AtanDown ^ 2) = N3.frac (6647413833771049873249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12979667962785305740769622171729976511110928182104079931772050195468406009815110150712366634533133144906241249 : Int) * (6647413833771049873249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (86281224373573941927846014530961476627945880695134032399189315493645639895282077116316111302194948344894130584308595482030465448001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082F03AtanP5 * (q11EdgeS005G028082F03AtanDown ^ 2)) = N3.frac (86281224373573941927846014530961476627945880695134032399189315493645639895282077116316111302194948344894130584308595482030465448001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86281224373573941927846014530961476627945880695134032399189315493645639895282077116316111302194948344894130584308595482030465448001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (86281224373573941927846014530961476627945880695134032399189315493645639895282077116316111302194948344894130584308595482030465448001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082F03AtanP5 * (q11EdgeS005G028082F03AtanDown ^ 2)) = q11EdgeS005G028082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F03AtanDown ^ 2) 5 q11EdgeS005G028082F03AtanP5 q11EdgeS005G028082F03AtanP6 q11EdgeS005G028082F03AtanP5_exact hBridge19
def q11EdgeS005G028082F03AtanSeries : QI := ⟨((-11443971114719482411505619900925322060593693329269222572804592516108537859762779989455625316431477039597944350208313502507175124290778353841387019419371098875783 : Rat) / (45045 * 2 ^ 520)), ((-11443971114578814497913831857839527703204891190127600396194981065524139047675382391514961167900186423918066922764215255073885334397166991929569604992299443935353 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G028082F03AtanShifted : QI := ⟨((2520825313432202656575581117627161869705618917749048851217146191267971867361931926637899042401163812454203016162869006579598265227485236978411128394711197718038248224653284649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2520825313445617794238565284124046947372870682107211114522954560301723736969244243957738228232943104803802675744787100057061234267425176206669220738663270925985731011248941783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G028082F03AtanPositive : QI := ⟨((20640547665014879135734403343741351509556562131824715443364827766370893417215457408650867719466944246682874150253065994353167981192306919200434551239951673217499188720897070377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20640547665028294273471112450204577442491185961129677308576435455886650213543907155808652078728247821694832260489394264210061795575509830127997739244458450190490263270124448471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G028082F03AtanValue : QI := ⟨((192391833175 : Rat) / 137438953472), ((769567332701 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_4c6578e09227fb8c : q11EdgeS005G028082F03AtanSeries.lo = N3.frac (-11443971114719482411505619900925322060593693329269222572804592516108537859762779989455625316431477039597944350208313502507175124290778353841387019419371098875783) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_31959345f7272d46 : q11EdgeS005G028082F03AtanSeries.hi = N3.frac (-11443971114578814497913831857839527703204891190127600396194981065524139047675382391514961167900186423918066922764215255073885334397166991929569604992299443935353) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F03AtanSeries_exact : atser q11EdgeS005G028082F03AtanRatio = q11EdgeS005G028082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G028082F03AtanRatio q11EdgeS005G028082F03AtanDown q11EdgeS005G028082F03AtanUp q11EdgeS005G028082F03AtanH0 q11EdgeS005G028082F03AtanP6 q11EdgeS005G028082F03AtanSeries
    q11EdgeS005G028082F03AtanDown_exact q11EdgeS005G028082F03AtanUp_exact q11EdgeS005G028082F03AtanH0_exact q11EdgeS005G028082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082F03AtanDown = N3.frac (-81531673807) (1099511627776) := by simp only [q11EdgeS005G028082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082F03AtanUp = N3.frac (-40765836903) (549755813888) := by simp only [q11EdgeS005G028082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G028082F03AtanH0 = N3.frac (8931150118816260378347265496554863577079114699081257999847881507615510954474080244290406001926440798521021504084736274583333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ae7d2686ef45140b
  have hBridge7 : q11EdgeS005G028082F03AtanP6 = N3.frac (86281224373573941927846014530961476627945880695134032399189315493645639895282077116316111302194948344894130584308595482030465448001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1d64c349130e97b0
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-81531673807 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G028082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-81531673807 : Int) * (8931150118816260378347265496554863577079114699081257999847881507615510954474080244290406001926440798521021504084736274583333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-728171618208676634134987656235537019445799581477832089830806730698895225513815937713828256328661584793512533303469236026948690994858731 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G028082F03AtanDown * q11EdgeS005G028082F03AtanH0) = N3.frac (-728171618208676634134987656235537019445799581477832089830806730698895225513815937713828256328661584793512533303469236026948690994858731) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G028082F03AtanDown) = N3.frac (81531673807) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-81531673807) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (81531673807 : Int) * (86281224373573941927846014530961476627945880695134032399189315493645639895282077116316111302194948344894130584308595482030465448001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (7034652641294808544056301986863333214512737845285006341715272882067527493189923949700904384189264531579122788748710719467221838942801652209807 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G028082F03AtanDown) * q11EdgeS005G028082F03AtanP6) = N3.frac (7034652641294808544056301986863333214512737845285006341715272882067527493189923949700904384189264531579122788748710719467221838942801652209807) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (7034652641294808544056301986863333214512737845285006341715272882067527493189923949700904384189264531579122788748710719467221838942801652209807 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (7034652641294808544056301986863333214512737845285006341715272882067527493189923949700904384189264531579122788748710719467221838942801652209807 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G028082F03AtanDown) * q11EdgeS005G028082F03AtanP6) / (13 : Rat)) = N3.frac (7034652641294808544056301986863333214512737845285006341715272882067527493189923949700904384189264531579122788748710719467221838942801652209807) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-728171618208676634134987656235537019445799581477832089830806730698895225513815937713828256328661584793512533303469236026948690994858731 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (7034652641294808544056301986863333214512737845285006341715272882067527493189923949700904384189264531579122788748710719467221838942801652209807 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11443971114719482411505619900925322060593693329269222572804592516108537859762779989455625316431477039597944350208313502507175124290778353841387019419371098875783 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G028082F03AtanDown * q11EdgeS005G028082F03AtanH0) - (((-q11EdgeS005G028082F03AtanDown) * q11EdgeS005G028082F03AtanP6) / (13 : Rat))) = N3.frac (-11443971114719482411505619900925322060593693329269222572804592516108537859762779989455625316431477039597944350208313502507175124290778353841387019419371098875783) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-728171618208676634134987656235537019445799581477832089830806730698895225513815937713828256328661584793512533303469236026948690994858731 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (7034652641294808544056301986863333214512737845285006341715272882067527493189923949700904384189264531579122788748710719467221838942801652209807 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11443971114719433661362815727902111750420924366370045999531324691014589772921707261490097510258505612330561918605109659186249095725492445994043145803921284913273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G028082F03AtanDown * q11EdgeS005G028082F03AtanH0) + (((-q11EdgeS005G028082F03AtanDown) * q11EdgeS005G028082F03AtanP6) / (13 : Rat))) = N3.frac (-11443971114719433661362815727902111750420924366370045999531324691014589772921707261490097510258505612330561918605109659186249095725492445994043145803921284913273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-40765836903 : Int) * 1099511627776 - (-81531673807 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G028082F03AtanUp - q11EdgeS005G028082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-11443971114719433661362815727902111750420924366370045999531324691014589772921707261490097510258505612330561918605109659186249095725492445994043145803921284913273 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11443971114578814497913831857839527703204891190127600396194981065524139047675382391514961167900186423918066922764215255073885334397166991929569604992299443935353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G028082F03AtanDown * q11EdgeS005G028082F03AtanH0) + (((-q11EdgeS005G028082F03AtanDown) * q11EdgeS005G028082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G028082F03AtanUp - q11EdgeS005G028082F03AtanDown)) = N3.frac (-11443971114578814497913831857839527703204891190127600396194981065524139047675382391514961167900186423918066922764215255073885334397166991929569604992299443935353) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G028082F03AtanSeries.lo = N3.frac (-11443971114719482411505619900925322060593693329269222572804592516108537859762779989455625316431477039597944350208313502507175124290778353841387019419371098875783) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c6578e09227fb8c
  have hBridge53 : q11EdgeS005G028082F03AtanSeries.hi = N3.frac (-11443971114578814497913831857839527703204891190127600396194981065524139047675382391514961167900186423918066922764215255073885334397166991929569604992299443935353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31959345f7272d46
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-11443971114719482411505619900925322060593693329269222572804592516108537859762779989455625316431477039597944350208313502507175124290778353841387019419371098875783 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-11443971114719482411505619900925322060593693329269222572804592516108537859762779989455625316431477039597944350208313502507175124290778353841387019419371098875783 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G028082F03AtanDown * q11EdgeS005G028082F03AtanH0) - (((-q11EdgeS005G028082F03AtanDown) * q11EdgeS005G028082F03AtanP6) / (13 : Rat))) = q11EdgeS005G028082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-11443971114578814497913831857839527703204891190127600396194981065524139047675382391514961167900186423918066922764215255073885334397166991929569604992299443935353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-11443971114578814497913831857839527703204891190127600396194981065524139047675382391514961167900186423918066922764215255073885334397166991929569604992299443935353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G028082F03AtanDown * q11EdgeS005G028082F03AtanH0) + (((-q11EdgeS005G028082F03AtanDown) * q11EdgeS005G028082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G028082F03AtanUp - q11EdgeS005G028082F03AtanDown)) = q11EdgeS005G028082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b7ef6240e61cb9be : q11EdgeS005G028082F03AtanShifted.lo = N3.frac (2520825313432202656575581117627161869705618917749048851217146191267971867361931926637899042401163812454203016162869006579598265227485236978411128394711197718038248224653284649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a452c9efe5831a85 : q11EdgeS005G028082F03AtanShifted.hi = N3.frac (2520825313445617794238565284124046947372870682107211114522954560301723736969244243957738228232943104803802675744787100057061234267425176206669220738663270925985731011248941783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F03AtanShifted_exact : atanS q11EdgeS005G028082F03AtanReduced = q11EdgeS005G028082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G028082F03AtanReduced q11EdgeS005G028082F03AtanRatio q11EdgeS005G028082F03AtanIndex q11EdgeS005G028082F03AtanSeries q11EdgeS005G028082F03AtanShifted
    q11EdgeS005G028082F03AtanIndex_exact q11EdgeS005G028082F03AtanRatio_exact q11EdgeS005G028082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G028082F03AtanSeries.lo = N3.frac (-11443971114719482411505619900925322060593693329269222572804592516108537859762779989455625316431477039597944350208313502507175124290778353841387019419371098875783) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c6578e09227fb8c
  have hBridge9 : q11EdgeS005G028082F03AtanSeries.hi = N3.frac (-11443971114578814497913831857839527703204891190127600396194981065524139047675382391514961167900186423918066922764215255073885334397166991929569604992299443935353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31959345f7272d46
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-11443971114719482411505619900925322060593693329269222572804592516108537859762779989455625316431477039597944350208313502507175124290778353841387019419371098875783 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2520825313432202656575581117627161869705618917749048851217146191267971867361931926637899042401163812454203016162869006579598265227485236978411128394711197718038248224653284649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G028082F03AtanSeries.lo) = N3.frac (2520825313432202656575581117627161869705618917749048851217146191267971867361931926637899042401163812454203016162869006579598265227485236978411128394711197718038248224653284649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-11443971114578814497913831857839527703204891190127600396194981065524139047675382391514961167900186423918066922764215255073885334397166991929569604992299443935353 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2520825313445617794238565284124046947372870682107211114522954560301723736969244243957738228232943104803802675744787100057061234267425176206669220738663270925985731011248941783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G028082F03AtanSeries.hi) = N3.frac (2520825313445617794238565284124046947372870682107211114522954560301723736969244243957738228232943104803802675744787100057061234267425176206669220738663270925985731011248941783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G028082F03AtanShifted.lo = N3.frac (2520825313432202656575581117627161869705618917749048851217146191267971867361931926637899042401163812454203016162869006579598265227485236978411128394711197718038248224653284649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7ef6240e61cb9be
  have hBridge21 : q11EdgeS005G028082F03AtanShifted.hi = N3.frac (2520825313445617794238565284124046947372870682107211114522954560301723736969244243957738228232943104803802675744787100057061234267425176206669220738663270925985731011248941783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a452c9efe5831a85
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2520825313432202656575581117627161869705618917749048851217146191267971867361931926637899042401163812454203016162869006579598265227485236978411128394711197718038248224653284649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2520825313432202656575581117627161869705618917749048851217146191267971867361931926637899042401163812454203016162869006579598265227485236978411128394711197718038248224653284649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G028082F03AtanSeries.lo) = q11EdgeS005G028082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2520825313445617794238565284124046947372870682107211114522954560301723736969244243957738228232943104803802675744787100057061234267425176206669220738663270925985731011248941783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2520825313445617794238565284124046947372870682107211114522954560301723736969244243957738228232943104803802675744787100057061234267425176206669220738663270925985731011248941783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G028082F03AtanSeries.hi) = q11EdgeS005G028082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G028082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_14485dea0b53b9a6 : q11EdgeS005G028082F03AtanPositive.lo = N3.frac (20640547665014879135734403343741351509556562131824715443364827766370893417215457408650867719466944246682874150253065994353167981192306919200434551239951673217499188720897070377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f2807144f455554f : q11EdgeS005G028082F03AtanPositive.hi = N3.frac (20640547665028294273471112450204577442491185961129677308576435455886650213543907155808652078728247821694832260489394264210061795575509830127997739244458450190490263270124448471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F03AtanPositive_exact : atanP q11EdgeS005G028082F03AtanMagnitude = q11EdgeS005G028082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G028082F03AtanMagnitude q11EdgeS005G028082F03AtanReduced q11EdgeS005G028082F03AtanShifted q11EdgeS005G028082F03AtanPositive
    q11EdgeS005G028082F03AtanReduced_exact q11EdgeS005G028082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082F03AtanMagnitude = N3.frac (57173787028892984642589) (9870872568725000000000) := by simp only [q11EdgeS005G028082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 9870872568725000000000 < (57173787028892984642589 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G028082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G028082F03AtanShifted.lo = N3.frac (2520825313432202656575581117627161869705618917749048851217146191267971867361931926637899042401163812454203016162869006579598265227485236978411128394711197718038248224653284649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7ef6240e61cb9be
  have hBridge24 : q11EdgeS005G028082F03AtanShifted.hi = N3.frac (2520825313445617794238565284124046947372870682107211114522954560301723736969244243957738228232943104803802675744787100057061234267425176206669220738663270925985731011248941783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a452c9efe5831a85
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2520825313445617794238565284124046947372870682107211114522954560301723736969244243957738228232943104803802675744787100057061234267425176206669220738663270925985731011248941783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20640547665014879135734403343741351509556562131824715443364827766370893417215457408650867719466944246682874150253065994353167981192306919200434551239951673217499188720897070377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G028082F03AtanShifted.hi) = N3.frac (20640547665014879135734403343741351509556562131824715443364827766370893417215457408650867719466944246682874150253065994353167981192306919200434551239951673217499188720897070377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2520825313432202656575581117627161869705618917749048851217146191267971867361931926637899042401163812454203016162869006579598265227485236978411128394711197718038248224653284649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20640547665028294273471112450204577442491185961129677308576435455886650213543907155808652078728247821694832260489394264210061795575509830127997739244458450190490263270124448471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G028082F03AtanShifted.lo) = N3.frac (20640547665028294273471112450204577442491185961129677308576435455886650213543907155808652078728247821694832260489394264210061795575509830127997739244458450190490263270124448471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G028082F03AtanPositive.lo = N3.frac (20640547665014879135734403343741351509556562131824715443364827766370893417215457408650867719466944246682874150253065994353167981192306919200434551239951673217499188720897070377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14485dea0b53b9a6
  have hBridge46 : q11EdgeS005G028082F03AtanPositive.hi = N3.frac (20640547665028294273471112450204577442491185961129677308576435455886650213543907155808652078728247821694832260489394264210061795575509830127997739244458450190490263270124448471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2807144f455554f
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20640547665014879135734403343741351509556562131824715443364827766370893417215457408650867719466944246682874150253065994353167981192306919200434551239951673217499188720897070377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20640547665014879135734403343741351509556562131824715443364827766370893417215457408650867719466944246682874150253065994353167981192306919200434551239951673217499188720897070377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G028082F03AtanShifted.hi) = q11EdgeS005G028082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20640547665028294273471112450204577442491185961129677308576435455886650213543907155808652078728247821694832260489394264210061795575509830127997739244458450190490263270124448471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20640547665028294273471112450204577442491185961129677308576435455886650213543907155808652078728247821694832260489394264210061795575509830127997739244458450190490263270124448471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G028082F03AtanShifted.lo) = q11EdgeS005G028082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G028082F03AtanValue_exact : atanI q11EdgeS005G028082F03AtanArgument = q11EdgeS005G028082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G028082F03AtanArgument q11EdgeS005G028082F03AtanMagnitude q11EdgeS005G028082F03AtanPositive q11EdgeS005G028082F03AtanValue
    q11EdgeS005G028082F03AtanMagnitude_exact q11EdgeS005G028082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082F03AtanArgument = N3.frac (57173787028892984642589) (9870872568725000000000) := by simp only [q11EdgeS005G028082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 9870872568725000000000 ≤ (57173787028892984642589 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G028082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082F03AtanPositive.lo = N3.frac (20640547665014879135734403343741351509556562131824715443364827766370893417215457408650867719466944246682874150253065994353167981192306919200434551239951673217499188720897070377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14485dea0b53b9a6
  have hBridge10 : q11EdgeS005G028082F03AtanPositive.hi = N3.frac (20640547665028294273471112450204577442491185961129677308576435455886650213543907155808652078728247821694832260489394264210061795575509830127997739244458450190490263270124448471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2807144f455554f
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1539134665400 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20640547665014879135734403343741351509556562131824715443364827766370893417215457408650867719466944246682874150253065994353167981192306919200434551239951673217499188720897070377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2801818931927725841295844167602559581469648224191879819999107310805221353295365738349220472869527438460975662080186818545942457359737041917330743793999478472957197164899991552 rfl
  have hInt13 : (20640547665014879135734403343741351509556562131824715443364827766370893417215457408650867719466944246682874150253065994353167981192306919200434551239951673217499188720897070377 : Int) * 1099511627776 < ((1539134665400 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11943169061340445212178568821757360799690215872209105524228378656783813332609490794122469658012507837425193406572407521315076674751203711091387608732344713527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS005G028082F03AtanPositive.lo) = N3.frac (1539134665400) 1099511627776 := root129_rdn_cert (1539134665400 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1539134665402 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20640547665028294273471112450204577442491185961129677308576435455886650213543907155808652078728247821694832260489394264210061795575509830127997739244458450190490263270124448471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2806930868387828944605458983247094349646775260210771865159785674844868503461619566866605031073672613644950633266704906345957351715335156839775964864465651613317128443444330495 rfl
  have hInt17 : (20640547665028294273471112450204577442491185961129677308576435455886650213543907155808652078728247821694832260489394264210061795575509830127997739244458450190490263270124448471 : Int) * 1099511627776 ≤ (1539134665402 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11938057124880342108868954006112826031513088836190213479067700292744166182443236965605085099808362662241218435385889433515061780395605596168942387661878540386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS005G028082F03AtanPositive.hi) = N3.frac (1539134665402) 1099511627776 := root129_rup_cert (1539134665402 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G028082F03AtanValue.lo = N3.frac (192391833175) (137438953472) := by simp only [q11EdgeS005G028082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G028082F03AtanValue.hi = N3.frac (769567332701) (549755813888) := by simp only [q11EdgeS005G028082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1539134665400 : Int) * 137438953472 = (192391833175 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G028082F03AtanPositive.lo) = q11EdgeS005G028082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1539134665402 : Int) * 549755813888 = (769567332701 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G028082F03AtanPositive.hi) = q11EdgeS005G028082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G028082F03 : EV := ⟨⟨((2039477369597 : Rat) / 1099511627776), ((509869342401 : Rat) / 274877906944)⟩, ⟨((2817178789575 : Rat) / 2199023255552), ((1408589394789 : Rat) / 1099511627776)⟩, ⟨((192391833175 : Rat) / 137438953472), ((769567332701 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G028082F03AtU_exact : edge q11EdgeS005G028082F03U q11EdgeS005G028082Y = q11EdgeS005G028082F03 := by
  refine q11Edge082_exact q11EdgeS005G028082F03U q11EdgeS005G028082Y q11EdgeS005G028082F03LogArgument q11EdgeS005G028082F03AtanArgument q11EdgeS005G028082F03LogValue q11EdgeS005G028082F03AtanValue q11EdgeS005G028082F03
    q11EdgeS005G028082F03LogArgument_exact q11EdgeS005G028082F03AtanArgument_exact q11EdgeS005G028082F03LogValue_exact q11EdgeS005G028082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082F03U = N3.frac (57173787028892984642589) (16113808892737770805000) := by simp only [q11EdgeS005G028082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 16113808892737770805000 ≤ (57173787028892984642589 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G028082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (3222761778547554161 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 3222761778547554161 ≤ (1974174513745000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G028082F03LogValue.lo = N3.frac (2817178789575) (1099511627776) := by simp only [q11EdgeS005G028082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G028082F03LogValue.hi = N3.frac (1408589394789) (549755813888) := by simp only [q11EdgeS005G028082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (2817178789575 : Int) * (2199023255552 : Int) = (2817178789575 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F03LogValue.lo) = N3.frac (2817178789575) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1408589394789 : Int) * (1099511627776 : Int) = (1408589394789 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F03LogValue.hi) = N3.frac (1408589394789) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G028082F03AtanValue.lo = N3.frac (192391833175) (137438953472) := by simp only [q11EdgeS005G028082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G028082F03AtanValue.hi = N3.frac (769567332701) (549755813888) := by simp only [q11EdgeS005G028082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2817178789575 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (618155534023 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F03LogValue.lo) - (1 : Rat)) = N3.frac (618155534023) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (35434640490650981125846319759360000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (57173787028892984642589 : Int) * (618155534023 : Int) * (35434640490650981125846319759360000 : Int) = (35342292852962613452257941084305547 : Int) * 16113808892737770805000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F03LogValue.lo) - (1 : Rat))) = N3.frac (35342292852962613452257941084305547) (35434640490650981125846319759360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (6920828220830269751141859328 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1974174513745000000 : Int) * (192391833175 : Int) * (6920828220830269751141859328 : Int) = (5934610214168199757662109375 : Int) * 3222761778547554161 * 137438953472 := by decide +kernel
  have hBridge52 : (q11EdgeS005G028082Y * q11EdgeS005G028082F03AtanValue.lo) = N3.frac (5934610214168199757662109375) (6920828220830269751141859328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (35434640490650981125846319759360000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (6920828220830269751141859328 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (35434640490650981125846319759360000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((35342292852962613452257941084305547 : Int) * 6920828220830269751141859328 + (5934610214168199757662109375 : Int) * 35434640490650981125846319759360000) * (35434640490650981125846319759360000 : Int) = (65727497149503796211487941084305547 : Int) * 35434640490650981125846319759360000 * 6920828220830269751141859328 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082F03AtanValue.lo)) = N3.frac (65727497149503796211487941084305547) (35434640490650981125846319759360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1408589394789 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (309077767013 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F03LogValue.hi) - (1 : Rat)) = N3.frac (309077767013) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (17717320245325490562923159879680000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (57173787028892984642589 : Int) * (309077767013 : Int) * (17717320245325490562923159879680000 : Int) = (17671146426567067406672310019116657 : Int) * 16113808892737770805000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F03LogValue.hi) - (1 : Rat))) = N3.frac (17671146426567067406672310019116657) (17717320245325490562923159879680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (27683312883321079004567437312 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1974174513745000000 : Int) * (769567332701 : Int) * (27683312883321079004567437312 : Int) = (23738440856703645507425703125 : Int) * 3222761778547554161 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G028082Y * q11EdgeS005G028082F03AtanValue.hi) = N3.frac (23738440856703645507425703125) (27683312883321079004567437312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17717320245325490562923159879680000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (27683312883321079004567437312 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (17717320245325490562923159879680000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((17671146426567067406672310019116657 : Int) * 27683312883321079004567437312 + (23738440856703645507425703125 : Int) * 17717320245325490562923159879680000) * (17717320245325490562923159879680000 : Int) = (32863748574857400531424760019116657 : Int) * 17717320245325490562923159879680000 * 27683312883321079004567437312 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082F03AtanValue.hi)) = N3.frac (32863748574857400531424760019116657) (17717320245325490562923159879680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (35434640490650981125846319759360000 : Nat) := by decide +kernel
  have hInt79 : (2039477369597 : Int) * 35434640490650981125846319759360000 ≤ (65727497149503796211487941084305547 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (65727497149503796211487941084305547 : Int) * 1099511627776 < ((2039477369597 : Int)+1) * 35434640490650981125846319759360000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082F03AtanValue.lo))) = N3.frac (2039477369597) 1099511627776 := root129_rdn_cert (2039477369597 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17717320245325490562923159879680000 : Nat) := by decide +kernel
  have hInt83 : ((2039477369604 : Int)-1) * 17717320245325490562923159879680000 < (32863748574857400531424760019116657 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (32863748574857400531424760019116657 : Int) * 1099511627776 ≤ (2039477369604 : Int) * 17717320245325490562923159879680000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082F03AtanValue.hi))) = N3.frac (2039477369604) 1099511627776 := root129_rup_cert (2039477369604 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G028082F03.g.lo = N3.frac (2039477369597) (1099511627776) := by simp only [q11EdgeS005G028082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2039477369597 : Int) * 1099511627776 = (2039477369597 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082F03AtanValue.lo))) = q11EdgeS005G028082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G028082F03.g.hi = N3.frac (509869342401) (274877906944) := by simp only [q11EdgeS005G028082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2039477369604 : Int) * 274877906944 = (509869342401 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082F03AtanValue.hi))) = q11EdgeS005G028082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G028082F03.l.lo = N3.frac (2817178789575) (2199023255552) := by simp only [q11EdgeS005G028082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2817178789575 : Int) * 2199023255552 = (2817178789575 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F03LogValue.lo) = q11EdgeS005G028082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G028082F03.l.hi = N3.frac (1408589394789) (1099511627776) := by simp only [q11EdgeS005G028082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1408589394789 : Int) * 1099511627776 = (1408589394789 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F03LogValue.hi) = q11EdgeS005G028082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G028082F03.a.lo = N3.frac (192391833175) (137438953472) := by simp only [q11EdgeS005G028082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (192391833175 : Int) * 137438953472 = (192391833175 : Int) * 137438953472 := by decide +kernel
  have hBridge110 : q11EdgeS005G028082F03AtanValue.lo = q11EdgeS005G028082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G028082F03.a.hi = N3.frac (769567332701) (549755813888) := by simp only [q11EdgeS005G028082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (769567332701 : Int) * 549755813888 = (769567332701 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G028082F03AtanValue.hi = q11EdgeS005G028082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G028082F03_exact : edge (q11EdgeS005G028082X + frequencyEdge 3) q11EdgeS005G028082Y = q11EdgeS005G028082F03 := by
  rw [q11EdgeS005G028082F03U_exact]
  exact q11EdgeS005G028082F03AtU_exact

end Li2Lean.P0.Q11Data
end
