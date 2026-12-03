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

def q11EdgeS005G028082P04U : Rat := ((-11309900765242541278661 : Rat) / 16113808892737770805000)
def q11EdgeS005G028082P04LogArgument : Rat := ((225347980587641500659328695423184512853952921 : Rat) / 259654837031674863180278301880710348025000000)
def q11EdgeS005G028082P04AtanArgument : Rat := ((-11309900765242541278661 : Rat) / 9870872568725000000000)
theorem q11EdgeS005G028082P04U_exact : q11EdgeS005G028082X - pinnedEdge 4 = q11EdgeS005G028082P04U := by
  have hBridge1 : q11EdgeS005G028082X = N3.frac (775455904310786825089) (16113808892737770805000) := by simp only [q11EdgeS005G028082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((775455904310786825089 : Int) * 32 - (24 : Int) * 16113808892737770805000) * (16113808892737770805000 : Int) = (-11309900765242541278661 : Int) * 16113808892737770805000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G028082X - pinnedEdge 4) = N3.frac (-11309900765242541278661) (16113808892737770805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G028082P04U = N3.frac (-11309900765242541278661) (16113808892737770805000) := by simp only [q11EdgeS005G028082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-11309900765242541278661 : Int) * 16113808892737770805000 = (-11309900765242541278661 : Int) * 16113808892737770805000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G028082X - pinnedEdge 4) = q11EdgeS005G028082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G028082P04LogArgument_exact : q11EdgeS005G028082P04U ^ 2 + q11EdgeS005G028082Y ^ 2 = q11EdgeS005G028082P04LogArgument := by
  have hBridge1 : q11EdgeS005G028082P04U = N3.frac (-11309900765242541278661) (16113808892737770805000) := by simp only [q11EdgeS005G028082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-11309900765242541278661 : Int) * (-11309900765242541278661 : Int) * (259654837031674863180278301880710348025000000 : Int) = (127913855319633820811203070423184512853952921 : Int) * 16113808892737770805000 * 16113808892737770805000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P04U * q11EdgeS005G028082P04U) = N3.frac (127913855319633820811203070423184512853952921) (259654837031674863180278301880710348025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P04U ^ 2) = (q11EdgeS005G028082P04U * q11EdgeS005G028082P04U) := pow_two q11EdgeS005G028082P04U
  have hBridge8 : (q11EdgeS005G028082P04U ^ 2) = N3.frac (127913855319633820811203070423184512853952921) (259654837031674863180278301880710348025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((127913855319633820811203070423184512853952921 : Int) * 10386193481266994527211132075228413921 + (3897365010720307193925025000000000000 : Int) * 259654837031674863180278301880710348025000000) * (259654837031674863180278301880710348025000000 : Int) = (225347980587641500659328695423184512853952921 : Int) * 259654837031674863180278301880710348025000000 * 10386193481266994527211132075228413921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G028082P04U ^ 2) + (q11EdgeS005G028082Y ^ 2)) = N3.frac (225347980587641500659328695423184512853952921) (259654837031674863180278301880710348025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G028082P04LogArgument = N3.frac (225347980587641500659328695423184512853952921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (225347980587641500659328695423184512853952921 : Int) * 259654837031674863180278301880710348025000000 = (225347980587641500659328695423184512853952921 : Int) * 259654837031674863180278301880710348025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G028082P04U ^ 2) + (q11EdgeS005G028082Y ^ 2)) = q11EdgeS005G028082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G028082P04AtanArgument_exact : q11EdgeS005G028082P04U / q11EdgeS005G028082Y = q11EdgeS005G028082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G028082P04U = N3.frac (-11309900765242541278661) (16113808892737770805000) := by simp only [q11EdgeS005G028082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082Y = N3.frac (1974174513745000000) (3222761778547554161) := by simp only [q11EdgeS005G028082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1974174513745000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-11309900765242541278661 : Int) * 3222761778547554161 * (9870872568725000000000 : Int) = (-11309900765242541278661 : Int) * 16113808892737770805000 * (1974174513745000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P04U / q11EdgeS005G028082Y) = N3.frac (-11309900765242541278661) (9870872568725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G028082P04AtanArgument = N3.frac (-11309900765242541278661) (9870872568725000000000) := by simp only [q11EdgeS005G028082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-11309900765242541278661 : Int) * 9870872568725000000000 = (-11309900765242541278661 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G028082P04U / q11EdgeS005G028082Y) = q11EdgeS005G028082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G028082P04LogK : Int := 0
def q11EdgeS005G028082P04LogDown : Rat := ((954238818673 : Rat) / 1099511627776)
def q11EdgeS005G028082P04LogUp : Rat := ((477119409337 : Rat) / 549755813888)
def q11EdgeS005G028082P04LogY : Rat := ((-145272809103 : Rat) / 2053750446449)
theorem q11EdgeS005G028082P04LogK_exact : logRed q11EdgeS005G028082P04LogArgument = q11EdgeS005G028082P04LogK := by
  have hBridge1 : q11EdgeS005G028082P04LogArgument = N3.frac (225347980587641500659328695423184512853952921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (259654837031674863180278301880710348025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (71326769502357854826658496867882352573245481 : Int) * 225347980587641500659328695423184512853952921 + (-61902730767290721267514126798445016799522118 : Int) * 259654837031674863180278301880710348025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G028082P04LogArgument.num = (225347980587641500659328695423184512853952921 : Int) ∧ q11EdgeS005G028082P04LogArgument.den = (259654837031674863180278301880710348025000000 : Nat) := N3.canonical hInt2 (71326769502357854826658496867882352573245481) (-61902730767290721267514126798445016799522118) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 225347980587641500659328695423184512853952921 := by decide +kernel
  have hInt6 : (225347980587641500659328695423184512853952921 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 225347980587641500659328695423184512853952921 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 147 ≤ 259654837031674863180278301880710348025000000 := by decide +kernel
  have hInt9 : (259654837031674863180278301880710348025000000 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 259654837031674863180278301880710348025000000 = 147 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (225347980587641500659328695423184512853952921 : Int) * 1 * (259654837031674863180278301880710348025000000 : Int) = (225347980587641500659328695423184512853952921 : Int) * 259654837031674863180278301880710348025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082P04LogArgument / pow2z (0 : Int)) = N3.frac (225347980587641500659328695423184512853952921) (259654837031674863180278301880710348025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (259654837031674863180278301880710348025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (225347980587641500659328695423184512853952921 : Int) * 3 ≤ (4 : Int) * 259654837031674863180278301880710348025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G028082P04LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (259654837031674863180278301880710348025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 259654837031674863180278301880710348025000000 ≤ (225347980587641500659328695423184512853952921 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G028082P04LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 147 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G028082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G028082P04LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 225347980587641500659328695423184512853952921 : Int) - (Nat.log2 259654837031674863180278301880710348025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G028082P04LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G028082P04LogDown_exact : rdn (q11EdgeS005G028082P04LogArgument / pow2z q11EdgeS005G028082P04LogK) = q11EdgeS005G028082P04LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G028082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G028082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G028082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P04LogArgument = N3.frac (225347980587641500659328695423184512853952921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (225347980587641500659328695423184512853952921 : Int) * 1 * (259654837031674863180278301880710348025000000 : Int) = (225347980587641500659328695423184512853952921 : Int) * 259654837031674863180278301880710348025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P04LogArgument / pow2z q11EdgeS005G028082P04LogK) = N3.frac (225347980587641500659328695423184512853952921) (259654837031674863180278301880710348025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (259654837031674863180278301880710348025000000 : Nat) := by decide +kernel
  have hInt17 : (954238818673 : Int) * 259654837031674863180278301880710348025000000 ≤ (225347980587641500659328695423184512853952921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (225347980587641500659328695423184512853952921 : Int) * 1099511627776 < ((954238818673 : Int)+1) * 259654837031674863180278301880710348025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G028082P04LogArgument / pow2z q11EdgeS005G028082P04LogK)) = N3.frac (954238818673) 1099511627776 := root129_rdn_cert (954238818673 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G028082P04LogDown = N3.frac (954238818673) (1099511627776) := by simp only [q11EdgeS005G028082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (954238818673 : Int) * 1099511627776 = (954238818673 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G028082P04LogArgument / pow2z q11EdgeS005G028082P04LogK)) = q11EdgeS005G028082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G028082P04LogUp_exact : rup (q11EdgeS005G028082P04LogArgument / pow2z q11EdgeS005G028082P04LogK) = q11EdgeS005G028082P04LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G028082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G028082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G028082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P04LogArgument = N3.frac (225347980587641500659328695423184512853952921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (225347980587641500659328695423184512853952921 : Int) * 1 * (259654837031674863180278301880710348025000000 : Int) = (225347980587641500659328695423184512853952921 : Int) * 259654837031674863180278301880710348025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P04LogArgument / pow2z q11EdgeS005G028082P04LogK) = N3.frac (225347980587641500659328695423184512853952921) (259654837031674863180278301880710348025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (259654837031674863180278301880710348025000000 : Nat) := by decide +kernel
  have hInt17 : ((954238818674 : Int)-1) * 259654837031674863180278301880710348025000000 < (225347980587641500659328695423184512853952921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (225347980587641500659328695423184512853952921 : Int) * 1099511627776 ≤ (954238818674 : Int) * 259654837031674863180278301880710348025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G028082P04LogArgument / pow2z q11EdgeS005G028082P04LogK)) = N3.frac (954238818674) 1099511627776 := root129_rup_cert (954238818674 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G028082P04LogUp = N3.frac (477119409337) (549755813888) := by simp only [q11EdgeS005G028082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (954238818674 : Int) * 549755813888 = (477119409337 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G028082P04LogArgument / pow2z q11EdgeS005G028082P04LogK)) = q11EdgeS005G028082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G028082P04LogY_exact : logCoordinate q11EdgeS005G028082P04LogDown = q11EdgeS005G028082P04LogY := by
  have hBridge1 : q11EdgeS005G028082P04LogDown = N3.frac (954238818673) (1099511627776) := by simp only [q11EdgeS005G028082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((954238818673 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-145272809103 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G028082P04LogDown - (1 : Rat)) = N3.frac (-145272809103) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((954238818673 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2053750446449 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G028082P04LogDown + (1 : Rat)) = N3.frac (2053750446449) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2053750446449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2053750446449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-145272809103 : Int) * 1099511627776 * (2053750446449 : Int) = (-145272809103 : Int) * 1099511627776 * (2053750446449 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G028082P04LogDown - (1 : Rat)) / (q11EdgeS005G028082P04LogDown + (1 : Rat))) = N3.frac (-145272809103) (2053750446449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G028082P04LogDown = ((q11EdgeS005G028082P04LogDown - (1 : Rat)) / (q11EdgeS005G028082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G028082P04LogDown = N3.frac (-145272809103) (2053750446449) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G028082P04LogY = N3.frac (-145272809103) (2053750446449) := by simp only [q11EdgeS005G028082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2053750446449 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2053750446449 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-145272809103 : Int) * 2053750446449 = (-145272809103 : Int) * 2053750446449 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G028082P04LogDown = q11EdgeS005G028082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G028082P04LogH0 : Rat := ((514829403902489589198331959979291526352103858905892298859860423562782583394410104232271143122934015039866439454348420633901452 : Rat) / 513969606725339711236454686756640000321633757059682829990602417776840021406987727285696073325581775169940250666347654581980385)
def q11EdgeS005G028082P04LogH1 : Rat := ((122221778981638907725746714638396432515712408041574026782882184041819369795774262143505838691058157089 : Rat) / 365563941336760575920500683872449733807613759300315665384090570052431876222728337018182850035387153155)
def q11EdgeS005G028082P04LogH2 : Rat := ((5798720311881470398830851120009133406241006627696457313614388733689256493152 : Rat) / 28889947632227906762533165913389875279012493705608878966520254108152304388385)
def q11EdgeS005G028082P04LogH3 : Rat := ((196461331656541867153052965143099590532465280814455 : Rat) / 1369876478201120252276055026912795594034236149598477)
def q11EdgeS005G028082P04LogH4 : Rat := ((46586737560766225100787092 : Rat) / 417571198732657214854250499)
def q11EdgeS005G028082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G028082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G028082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G028082P04LogP1 : Rat := ((21104189064676679664609 : Rat) / 4217890896289466816709601)
def q11EdgeS005G028082P04LogP2 : Rat := ((445386796077618747251802786640447348727122881 : Rat) / 17790603613001561717870844505360981740704365579201)
def q11EdgeS005G028082P04LogP3 : Rat := ((9399527151332663848703956554723774887209210523194766158176609818529 : Rat) / 75038825018773783798787443930882792932499983650932153159792867813382608801)
def q11EdgeS005G028082P04LogP4 : Rat := ((198369398120286346302053166656260139956220245348995847678279210891893878141846860073740161 : Rat) / 316505576914944221576191068287835267365899358701572004661550277101672620106258300448643160203798401)
def q11EdgeS005G028082P04LogP5 : Rat := ((4186425282576641803965031840348330057024217234165505547519444115205128097090297074348810588756337549153693662049 : Rat) / 1334985991494388860354427757809454546289957810544630727248317968251532523135033057884924865780731883558286365367136765148001)
def q11EdgeS005G028082P04LogP6 : Rat := ((88351110668639942557208656830735607612203895753156370504597056733363606859115302574959307961697427351819650557005132111164846311723841 : Rat) / 5630825260198150354482547392777265897773707858900916201837125324433971619690659198693465694290406432082404528009148889208524824093713233920602657601)
theorem q11EdgeS005G028082P04LogH6_exact : hsum (q11EdgeS005G028082P04LogY ^ 2) 6 0 = q11EdgeS005G028082P04LogH6 := by
  have hBridge1 : q11EdgeS005G028082P04LogY = N3.frac (-145272809103) (2053750446449) := by simp only [q11EdgeS005G028082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2053750446449 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2053750446449 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4217890896289466816709601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-145272809103 : Int) * (-145272809103 : Int) * (4217890896289466816709601 : Int) = (21104189064676679664609 : Int) * 2053750446449 * 2053750446449 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogY) = N3.frac (21104189064676679664609) (4217890896289466816709601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P04LogY ^ 2) = (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogY) := pow_two q11EdgeS005G028082P04LogY
  have hBridge8 : (q11EdgeS005G028082P04LogY ^ 2) = N3.frac (21104189064676679664609) (4217890896289466816709601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G028082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G028082P04LogH5_exact : hsum (q11EdgeS005G028082P04LogY ^ 2) 5 1 = q11EdgeS005G028082P04LogH5 := by
  have hBridge1 : q11EdgeS005G028082P04LogY = N3.frac (-145272809103) (2053750446449) := by simp only [q11EdgeS005G028082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2053750446449 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2053750446449 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4217890896289466816709601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-145272809103 : Int) * (-145272809103 : Int) * (4217890896289466816709601 : Int) = (21104189064676679664609 : Int) * 2053750446449 * 2053750446449 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogY) = N3.frac (21104189064676679664609) (4217890896289466816709601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P04LogY ^ 2) = (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogY) := pow_two q11EdgeS005G028082P04LogY
  have hBridge8 : (q11EdgeS005G028082P04LogY ^ 2) = N3.frac (21104189064676679664609) (4217890896289466816709601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4217890896289466816709601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21104189064676679664609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4217890896289466816709601 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P04LogY ^ 2) * q11EdgeS005G028082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G028082P04LogY ^ 2) * q11EdgeS005G028082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G028082P04LogY ^ 2) * q11EdgeS005G028082P04LogH6)) = q11EdgeS005G028082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P04LogY ^ 2) 5 0 q11EdgeS005G028082P04LogH6 q11EdgeS005G028082P04LogH5 q11EdgeS005G028082P04LogH6_exact hBridge32
theorem q11EdgeS005G028082P04LogH4_exact : hsum (q11EdgeS005G028082P04LogY ^ 2) 4 2 = q11EdgeS005G028082P04LogH4 := by
  have hBridge1 : q11EdgeS005G028082P04LogY = N3.frac (-145272809103) (2053750446449) := by simp only [q11EdgeS005G028082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2053750446449 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2053750446449 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4217890896289466816709601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-145272809103 : Int) * (-145272809103 : Int) * (4217890896289466816709601 : Int) = (21104189064676679664609 : Int) * 2053750446449 * 2053750446449 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogY) = N3.frac (21104189064676679664609) (4217890896289466816709601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P04LogY ^ 2) = (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogY) := pow_two q11EdgeS005G028082P04LogY
  have hBridge8 : (q11EdgeS005G028082P04LogY ^ 2) = N3.frac (21104189064676679664609) (4217890896289466816709601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P04LogH4 = N3.frac (46586737560766225100787092) (417571198732657214854250499) := by simp only [q11EdgeS005G028082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4217890896289466816709601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (46396799859184134983805611 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21104189064676679664609 : Int) * (1 : Int) * (46396799859184134983805611 : Int) = (21104189064676679664609 : Int) * 4217890896289466816709601 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P04LogY ^ 2) * q11EdgeS005G028082P04LogH5) = N3.frac (21104189064676679664609) (46396799859184134983805611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (46396799859184134983805611 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (417571198732657214854250499 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 46396799859184134983805611 + (21104189064676679664609 : Int) * 9) * (417571198732657214854250499 : Int) = (46586737560766225100787092 : Int) * 9 * 46396799859184134983805611 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G028082P04LogY ^ 2) * q11EdgeS005G028082P04LogH5)) = N3.frac (46586737560766225100787092) (417571198732657214854250499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (417571198732657214854250499 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (417571198732657214854250499 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (46586737560766225100787092 : Int) * 417571198732657214854250499 = (46586737560766225100787092 : Int) * 417571198732657214854250499 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G028082P04LogY ^ 2) * q11EdgeS005G028082P04LogH5)) = q11EdgeS005G028082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P04LogY ^ 2) 4 1 q11EdgeS005G028082P04LogH5 q11EdgeS005G028082P04LogH4 q11EdgeS005G028082P04LogH5_exact hBridge32
theorem q11EdgeS005G028082P04LogH3_exact : hsum (q11EdgeS005G028082P04LogY ^ 2) 3 3 = q11EdgeS005G028082P04LogH3 := by
  have hBridge1 : q11EdgeS005G028082P04LogY = N3.frac (-145272809103) (2053750446449) := by simp only [q11EdgeS005G028082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2053750446449 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2053750446449 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4217890896289466816709601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-145272809103 : Int) * (-145272809103 : Int) * (4217890896289466816709601 : Int) = (21104189064676679664609 : Int) * 2053750446449 * 2053750446449 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogY) = N3.frac (21104189064676679664609) (4217890896289466816709601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P04LogY ^ 2) = (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogY) := pow_two q11EdgeS005G028082P04LogY
  have hBridge8 : (q11EdgeS005G028082P04LogY ^ 2) = N3.frac (21104189064676679664609) (4217890896289466816709601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P04LogH3 = N3.frac (196461331656541867153052965143099590532465280814455) (1369876478201120252276055026912795594034236149598477) := by simp only [q11EdgeS005G028082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P04LogH4 = N3.frac (46586737560766225100787092) (417571198732657214854250499) := by simp only [q11EdgeS005G028082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4217890896289466816709601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (417571198732657214854250499 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (195696639743017178896579289558970799147748021371211 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21104189064676679664609 : Int) * (46586737560766225100787092 : Int) * (195696639743017178896579289558970799147748021371211 : Int) = (109241701932098322353382226304113054959608491892 : Int) * 4217890896289466816709601 * 417571198732657214854250499 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P04LogY ^ 2) * q11EdgeS005G028082P04LogH4) = N3.frac (109241701932098322353382226304113054959608491892) (195696639743017178896579289558970799147748021371211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (195696639743017178896579289558970799147748021371211 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1369876478201120252276055026912795594034236149598477 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 195696639743017178896579289558970799147748021371211 + (109241701932098322353382226304113054959608491892 : Int) * 7) * (1369876478201120252276055026912795594034236149598477 : Int) = (196461331656541867153052965143099590532465280814455 : Int) * 7 * 195696639743017178896579289558970799147748021371211 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G028082P04LogY ^ 2) * q11EdgeS005G028082P04LogH4)) = N3.frac (196461331656541867153052965143099590532465280814455) (1369876478201120252276055026912795594034236149598477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1369876478201120252276055026912795594034236149598477 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1369876478201120252276055026912795594034236149598477 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (196461331656541867153052965143099590532465280814455 : Int) * 1369876478201120252276055026912795594034236149598477 = (196461331656541867153052965143099590532465280814455 : Int) * 1369876478201120252276055026912795594034236149598477 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G028082P04LogY ^ 2) * q11EdgeS005G028082P04LogH4)) = q11EdgeS005G028082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P04LogY ^ 2) 3 2 q11EdgeS005G028082P04LogH4 q11EdgeS005G028082P04LogH3 q11EdgeS005G028082P04LogH4_exact hBridge32
theorem q11EdgeS005G028082P04LogH2_exact : hsum (q11EdgeS005G028082P04LogY ^ 2) 2 4 = q11EdgeS005G028082P04LogH2 := by
  have hBridge1 : q11EdgeS005G028082P04LogY = N3.frac (-145272809103) (2053750446449) := by simp only [q11EdgeS005G028082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2053750446449 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2053750446449 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4217890896289466816709601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-145272809103 : Int) * (-145272809103 : Int) * (4217890896289466816709601 : Int) = (21104189064676679664609 : Int) * 2053750446449 * 2053750446449 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogY) = N3.frac (21104189064676679664609) (4217890896289466816709601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P04LogY ^ 2) = (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogY) := pow_two q11EdgeS005G028082P04LogY
  have hBridge8 : (q11EdgeS005G028082P04LogY ^ 2) = N3.frac (21104189064676679664609) (4217890896289466816709601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P04LogH2 = N3.frac (5798720311881470398830851120009133406241006627696457313614388733689256493152) (28889947632227906762533165913389875279012493705608878966520254108152304388385) := by simp only [q11EdgeS005G028082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P04LogH3 = N3.frac (196461331656541867153052965143099590532465280814455) (1369876478201120252276055026912795594034236149598477) := by simp only [q11EdgeS005G028082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4217890896289466816709601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1369876478201120252276055026912795594034236149598477 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5777989526445581352506633182677975055802498741121775793304050821630460877677 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21104189064676679664609 : Int) * (196461331656541867153052965143099590532465280814455 : Int) * (5777989526445581352506633182677975055802498741121775793304050821630460877677 : Int) = (4146157087177809264843587466231670087701577314936304062067582411759123095 : Int) * 4217890896289466816709601 * 1369876478201120252276055026912795594034236149598477 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P04LogY ^ 2) * q11EdgeS005G028082P04LogH3) = N3.frac (4146157087177809264843587466231670087701577314936304062067582411759123095) (5777989526445581352506633182677975055802498741121775793304050821630460877677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5777989526445581352506633182677975055802498741121775793304050821630460877677 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (28889947632227906762533165913389875279012493705608878966520254108152304388385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5777989526445581352506633182677975055802498741121775793304050821630460877677 + (4146157087177809264843587466231670087701577314936304062067582411759123095 : Int) * 5) * (28889947632227906762533165913389875279012493705608878966520254108152304388385 : Int) = (5798720311881470398830851120009133406241006627696457313614388733689256493152 : Int) * 5 * 5777989526445581352506633182677975055802498741121775793304050821630460877677 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G028082P04LogY ^ 2) * q11EdgeS005G028082P04LogH3)) = N3.frac (5798720311881470398830851120009133406241006627696457313614388733689256493152) (28889947632227906762533165913389875279012493705608878966520254108152304388385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28889947632227906762533165913389875279012493705608878966520254108152304388385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (28889947632227906762533165913389875279012493705608878966520254108152304388385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5798720311881470398830851120009133406241006627696457313614388733689256493152 : Int) * 28889947632227906762533165913389875279012493705608878966520254108152304388385 = (5798720311881470398830851120009133406241006627696457313614388733689256493152 : Int) * 28889947632227906762533165913389875279012493705608878966520254108152304388385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G028082P04LogY ^ 2) * q11EdgeS005G028082P04LogH3)) = q11EdgeS005G028082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P04LogY ^ 2) 2 3 q11EdgeS005G028082P04LogH3 q11EdgeS005G028082P04LogH2 q11EdgeS005G028082P04LogH3_exact hBridge32
theorem q11EdgeS005G028082P04LogH1_exact : hsum (q11EdgeS005G028082P04LogY ^ 2) 1 5 = q11EdgeS005G028082P04LogH1 := by
  have hBridge1 : q11EdgeS005G028082P04LogY = N3.frac (-145272809103) (2053750446449) := by simp only [q11EdgeS005G028082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2053750446449 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2053750446449 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4217890896289466816709601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-145272809103 : Int) * (-145272809103 : Int) * (4217890896289466816709601 : Int) = (21104189064676679664609 : Int) * 2053750446449 * 2053750446449 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogY) = N3.frac (21104189064676679664609) (4217890896289466816709601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P04LogY ^ 2) = (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogY) := pow_two q11EdgeS005G028082P04LogY
  have hBridge8 : (q11EdgeS005G028082P04LogY ^ 2) = N3.frac (21104189064676679664609) (4217890896289466816709601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P04LogH1 = N3.frac (122221778981638907725746714638396432515712408041574026782882184041819369795774262143505838691058157089) (365563941336760575920500683872449733807613759300315665384090570052431876222728337018182850035387153155) := by simp only [q11EdgeS005G028082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P04LogH2 = N3.frac (5798720311881470398830851120009133406241006627696457313614388733689256493152) (28889947632227906762533165913389875279012493705608878966520254108152304388385) := by simp only [q11EdgeS005G028082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4217890896289466816709601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (28889947632227906762533165913389875279012493705608878966520254108152304388385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (121854647112253525306833561290816577935871253100105221794696856684143958740909445672727616678462384385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21104189064676679664609 : Int) * (5798720311881470398830851120009133406241006627696457313614388733689256493152 : Int) * (121854647112253525306833561290816577935871253100105221794696856684143958740909445672727616678462384385 : Int) = (122377289795127472971051115859951526613718313822934996061775785891803684954938823592740670865257568 : Int) * 4217890896289466816709601 * 28889947632227906762533165913389875279012493705608878966520254108152304388385 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P04LogY ^ 2) * q11EdgeS005G028082P04LogH2) = N3.frac (122377289795127472971051115859951526613718313822934996061775785891803684954938823592740670865257568) (121854647112253525306833561290816577935871253100105221794696856684143958740909445672727616678462384385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (121854647112253525306833561290816577935871253100105221794696856684143958740909445672727616678462384385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (365563941336760575920500683872449733807613759300315665384090570052431876222728337018182850035387153155 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 121854647112253525306833561290816577935871253100105221794696856684143958740909445672727616678462384385 + (122377289795127472971051115859951526613718313822934996061775785891803684954938823592740670865257568 : Int) * 3) * (365563941336760575920500683872449733807613759300315665384090570052431876222728337018182850035387153155 : Int) = (122221778981638907725746714638396432515712408041574026782882184041819369795774262143505838691058157089 : Int) * 3 * 121854647112253525306833561290816577935871253100105221794696856684143958740909445672727616678462384385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G028082P04LogY ^ 2) * q11EdgeS005G028082P04LogH2)) = N3.frac (122221778981638907725746714638396432515712408041574026782882184041819369795774262143505838691058157089) (365563941336760575920500683872449733807613759300315665384090570052431876222728337018182850035387153155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (365563941336760575920500683872449733807613759300315665384090570052431876222728337018182850035387153155 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (365563941336760575920500683872449733807613759300315665384090570052431876222728337018182850035387153155 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (122221778981638907725746714638396432515712408041574026782882184041819369795774262143505838691058157089 : Int) * 365563941336760575920500683872449733807613759300315665384090570052431876222728337018182850035387153155 = (122221778981638907725746714638396432515712408041574026782882184041819369795774262143505838691058157089 : Int) * 365563941336760575920500683872449733807613759300315665384090570052431876222728337018182850035387153155 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G028082P04LogY ^ 2) * q11EdgeS005G028082P04LogH2)) = q11EdgeS005G028082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P04LogY ^ 2) 1 4 q11EdgeS005G028082P04LogH2 q11EdgeS005G028082P04LogH1 q11EdgeS005G028082P04LogH2_exact hBridge32
theorem q11EdgeS005G028082P04LogH0_exact : hsum (q11EdgeS005G028082P04LogY ^ 2) 0 6 = q11EdgeS005G028082P04LogH0 := by
  have hBridge1 : q11EdgeS005G028082P04LogY = N3.frac (-145272809103) (2053750446449) := by simp only [q11EdgeS005G028082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2053750446449 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2053750446449 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4217890896289466816709601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-145272809103 : Int) * (-145272809103 : Int) * (4217890896289466816709601 : Int) = (21104189064676679664609 : Int) * 2053750446449 * 2053750446449 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogY) = N3.frac (21104189064676679664609) (4217890896289466816709601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P04LogY ^ 2) = (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogY) := pow_two q11EdgeS005G028082P04LogY
  have hBridge8 : (q11EdgeS005G028082P04LogY ^ 2) = N3.frac (21104189064676679664609) (4217890896289466816709601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P04LogH0 = N3.frac (514829403902489589198331959979291526352103858905892298859860423562782583394410104232271143122934015039866439454348420633901452) (513969606725339711236454686756640000321633757059682829990602417776840021406987727285696073325581775169940250666347654581980385) := by simp only [q11EdgeS005G028082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P04LogH1 = N3.frac (122221778981638907725746714638396432515712408041574026782882184041819369795774262143505838691058157089) (365563941336760575920500683872449733807613759300315665384090570052431876222728337018182850035387153155) := by simp only [q11EdgeS005G028082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4217890896289466816709601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (365563941336760575920500683872449733807613759300315665384090570052431876222728337018182850035387153155 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (513969606725339711236454686756640000321633757059682829990602417776840021406987727285696073325581775169940250666347654581980385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21104189064676679664609 : Int) * (122221778981638907725746714638396432515712408041574026782882184041819369795774262143505838691058157089 : Int) * (513969606725339711236454686756640000321633757059682829990602417776840021406987727285696073325581775169940250666347654581980385 : Int) = (859797177149877961877273222651526030470101846209468869258005785942561987422376946575069797352239869926188788000766051921067 : Int) * 4217890896289466816709601 * 365563941336760575920500683872449733807613759300315665384090570052431876222728337018182850035387153155 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P04LogY ^ 2) * q11EdgeS005G028082P04LogH1) = N3.frac (859797177149877961877273222651526030470101846209468869258005785942561987422376946575069797352239869926188788000766051921067) (513969606725339711236454686756640000321633757059682829990602417776840021406987727285696073325581775169940250666347654581980385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (513969606725339711236454686756640000321633757059682829990602417776840021406987727285696073325581775169940250666347654581980385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (513969606725339711236454686756640000321633757059682829990602417776840021406987727285696073325581775169940250666347654581980385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 513969606725339711236454686756640000321633757059682829990602417776840021406987727285696073325581775169940250666347654581980385 + (859797177149877961877273222651526030470101846209468869258005785942561987422376946575069797352239869926188788000766051921067 : Int) * 1) * (513969606725339711236454686756640000321633757059682829990602417776840021406987727285696073325581775169940250666347654581980385 : Int) = (514829403902489589198331959979291526352103858905892298859860423562782583394410104232271143122934015039866439454348420633901452 : Int) * 1 * 513969606725339711236454686756640000321633757059682829990602417776840021406987727285696073325581775169940250666347654581980385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G028082P04LogY ^ 2) * q11EdgeS005G028082P04LogH1)) = N3.frac (514829403902489589198331959979291526352103858905892298859860423562782583394410104232271143122934015039866439454348420633901452) (513969606725339711236454686756640000321633757059682829990602417776840021406987727285696073325581775169940250666347654581980385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (513969606725339711236454686756640000321633757059682829990602417776840021406987727285696073325581775169940250666347654581980385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (513969606725339711236454686756640000321633757059682829990602417776840021406987727285696073325581775169940250666347654581980385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (514829403902489589198331959979291526352103858905892298859860423562782583394410104232271143122934015039866439454348420633901452 : Int) * 513969606725339711236454686756640000321633757059682829990602417776840021406987727285696073325581775169940250666347654581980385 = (514829403902489589198331959979291526352103858905892298859860423562782583394410104232271143122934015039866439454348420633901452 : Int) * 513969606725339711236454686756640000321633757059682829990602417776840021406987727285696073325581775169940250666347654581980385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G028082P04LogY ^ 2) * q11EdgeS005G028082P04LogH1)) = q11EdgeS005G028082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P04LogY ^ 2) 0 5 q11EdgeS005G028082P04LogH1 q11EdgeS005G028082P04LogH0 q11EdgeS005G028082P04LogH1_exact hBridge32
theorem q11EdgeS005G028082P04LogP0_exact : (q11EdgeS005G028082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G028082P04LogP0 := by
  have hBridge1 : q11EdgeS005G028082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G028082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G028082P04LogP1_exact : (q11EdgeS005G028082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G028082P04LogP1 := by
  have hBridge1 : q11EdgeS005G028082P04LogP1 = N3.frac (21104189064676679664609) (4217890896289466816709601) := by simp only [q11EdgeS005G028082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P04LogY = N3.frac (-145272809103) (2053750446449) := by simp only [q11EdgeS005G028082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2053750446449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2053750446449 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4217890896289466816709601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-145272809103 : Int) * (-145272809103 : Int) * (4217890896289466816709601 : Int) = (21104189064676679664609 : Int) * 2053750446449 * 2053750446449 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogY) = N3.frac (21104189064676679664609) (4217890896289466816709601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P04LogY ^ 2) = (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogY) := pow_two q11EdgeS005G028082P04LogY
  have hBridge10 : (q11EdgeS005G028082P04LogY ^ 2) = N3.frac (21104189064676679664609) (4217890896289466816709601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4217890896289466816709601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4217890896289466816709601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (21104189064676679664609 : Int) * (4217890896289466816709601 : Int) = (21104189064676679664609 : Int) * 1 * 4217890896289466816709601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P04LogP0 * (q11EdgeS005G028082P04LogY ^ 2)) = N3.frac (21104189064676679664609) (4217890896289466816709601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4217890896289466816709601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4217890896289466816709601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21104189064676679664609 : Int) * 4217890896289466816709601 = (21104189064676679664609 : Int) * 4217890896289466816709601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P04LogP0 * (q11EdgeS005G028082P04LogY ^ 2)) = q11EdgeS005G028082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P04LogY ^ 2) 0 q11EdgeS005G028082P04LogP0 q11EdgeS005G028082P04LogP1 q11EdgeS005G028082P04LogP0_exact hBridge19
theorem q11EdgeS005G028082P04LogP2_exact : (q11EdgeS005G028082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G028082P04LogP2 := by
  have hBridge1 : q11EdgeS005G028082P04LogP2 = N3.frac (445386796077618747251802786640447348727122881) (17790603613001561717870844505360981740704365579201) := by simp only [q11EdgeS005G028082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P04LogP1 = N3.frac (21104189064676679664609) (4217890896289466816709601) := by simp only [q11EdgeS005G028082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P04LogY = N3.frac (-145272809103) (2053750446449) := by simp only [q11EdgeS005G028082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2053750446449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2053750446449 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4217890896289466816709601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-145272809103 : Int) * (-145272809103 : Int) * (4217890896289466816709601 : Int) = (21104189064676679664609 : Int) * 2053750446449 * 2053750446449 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogY) = N3.frac (21104189064676679664609) (4217890896289466816709601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P04LogY ^ 2) = (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogY) := pow_two q11EdgeS005G028082P04LogY
  have hBridge10 : (q11EdgeS005G028082P04LogY ^ 2) = N3.frac (21104189064676679664609) (4217890896289466816709601) := hBridge9.trans hBridge8
  have hInt11 : (4217890896289466816709601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4217890896289466816709601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17790603613001561717870844505360981740704365579201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21104189064676679664609 : Int) * (21104189064676679664609 : Int) * (17790603613001561717870844505360981740704365579201 : Int) = (445386796077618747251802786640447348727122881 : Int) * 4217890896289466816709601 * 4217890896289466816709601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P04LogP1 * (q11EdgeS005G028082P04LogY ^ 2)) = N3.frac (445386796077618747251802786640447348727122881) (17790603613001561717870844505360981740704365579201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17790603613001561717870844505360981740704365579201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17790603613001561717870844505360981740704365579201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (445386796077618747251802786640447348727122881 : Int) * 17790603613001561717870844505360981740704365579201 = (445386796077618747251802786640447348727122881 : Int) * 17790603613001561717870844505360981740704365579201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P04LogP1 * (q11EdgeS005G028082P04LogY ^ 2)) = q11EdgeS005G028082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P04LogY ^ 2) 1 q11EdgeS005G028082P04LogP1 q11EdgeS005G028082P04LogP2 q11EdgeS005G028082P04LogP1_exact hBridge19
theorem q11EdgeS005G028082P04LogP3_exact : (q11EdgeS005G028082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G028082P04LogP3 := by
  have hBridge1 : q11EdgeS005G028082P04LogP3 = N3.frac (9399527151332663848703956554723774887209210523194766158176609818529) (75038825018773783798787443930882792932499983650932153159792867813382608801) := by simp only [q11EdgeS005G028082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P04LogP2 = N3.frac (445386796077618747251802786640447348727122881) (17790603613001561717870844505360981740704365579201) := by simp only [q11EdgeS005G028082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P04LogY = N3.frac (-145272809103) (2053750446449) := by simp only [q11EdgeS005G028082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2053750446449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2053750446449 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4217890896289466816709601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-145272809103 : Int) * (-145272809103 : Int) * (4217890896289466816709601 : Int) = (21104189064676679664609 : Int) * 2053750446449 * 2053750446449 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogY) = N3.frac (21104189064676679664609) (4217890896289466816709601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P04LogY ^ 2) = (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogY) := pow_two q11EdgeS005G028082P04LogY
  have hBridge10 : (q11EdgeS005G028082P04LogY ^ 2) = N3.frac (21104189064676679664609) (4217890896289466816709601) := hBridge9.trans hBridge8
  have hInt11 : (17790603613001561717870844505360981740704365579201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4217890896289466816709601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (75038825018773783798787443930882792932499983650932153159792867813382608801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (445386796077618747251802786640447348727122881 : Int) * (21104189064676679664609 : Int) * (75038825018773783798787443930882792932499983650932153159792867813382608801 : Int) = (9399527151332663848703956554723774887209210523194766158176609818529 : Int) * 17790603613001561717870844505360981740704365579201 * 4217890896289466816709601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P04LogP2 * (q11EdgeS005G028082P04LogY ^ 2)) = N3.frac (9399527151332663848703956554723774887209210523194766158176609818529) (75038825018773783798787443930882792932499983650932153159792867813382608801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (75038825018773783798787443930882792932499983650932153159792867813382608801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (75038825018773783798787443930882792932499983650932153159792867813382608801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9399527151332663848703956554723774887209210523194766158176609818529 : Int) * 75038825018773783798787443930882792932499983650932153159792867813382608801 = (9399527151332663848703956554723774887209210523194766158176609818529 : Int) * 75038825018773783798787443930882792932499983650932153159792867813382608801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P04LogP2 * (q11EdgeS005G028082P04LogY ^ 2)) = q11EdgeS005G028082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P04LogY ^ 2) 2 q11EdgeS005G028082P04LogP2 q11EdgeS005G028082P04LogP3 q11EdgeS005G028082P04LogP2_exact hBridge19
theorem q11EdgeS005G028082P04LogP4_exact : (q11EdgeS005G028082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G028082P04LogP4 := by
  have hBridge1 : q11EdgeS005G028082P04LogP4 = N3.frac (198369398120286346302053166656260139956220245348995847678279210891893878141846860073740161) (316505576914944221576191068287835267365899358701572004661550277101672620106258300448643160203798401) := by simp only [q11EdgeS005G028082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P04LogP3 = N3.frac (9399527151332663848703956554723774887209210523194766158176609818529) (75038825018773783798787443930882792932499983650932153159792867813382608801) := by simp only [q11EdgeS005G028082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P04LogY = N3.frac (-145272809103) (2053750446449) := by simp only [q11EdgeS005G028082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2053750446449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2053750446449 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4217890896289466816709601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-145272809103 : Int) * (-145272809103 : Int) * (4217890896289466816709601 : Int) = (21104189064676679664609 : Int) * 2053750446449 * 2053750446449 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogY) = N3.frac (21104189064676679664609) (4217890896289466816709601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P04LogY ^ 2) = (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogY) := pow_two q11EdgeS005G028082P04LogY
  have hBridge10 : (q11EdgeS005G028082P04LogY ^ 2) = N3.frac (21104189064676679664609) (4217890896289466816709601) := hBridge9.trans hBridge8
  have hInt11 : (75038825018773783798787443930882792932499983650932153159792867813382608801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4217890896289466816709601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (316505576914944221576191068287835267365899358701572004661550277101672620106258300448643160203798401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9399527151332663848703956554723774887209210523194766158176609818529 : Int) * (21104189064676679664609 : Int) * (316505576914944221576191068287835267365899358701572004661550277101672620106258300448643160203798401 : Int) = (198369398120286346302053166656260139956220245348995847678279210891893878141846860073740161 : Int) * 75038825018773783798787443930882792932499983650932153159792867813382608801 * 4217890896289466816709601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P04LogP3 * (q11EdgeS005G028082P04LogY ^ 2)) = N3.frac (198369398120286346302053166656260139956220245348995847678279210891893878141846860073740161) (316505576914944221576191068287835267365899358701572004661550277101672620106258300448643160203798401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (316505576914944221576191068287835267365899358701572004661550277101672620106258300448643160203798401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (316505576914944221576191068287835267365899358701572004661550277101672620106258300448643160203798401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (198369398120286346302053166656260139956220245348995847678279210891893878141846860073740161 : Int) * 316505576914944221576191068287835267365899358701572004661550277101672620106258300448643160203798401 = (198369398120286346302053166656260139956220245348995847678279210891893878141846860073740161 : Int) * 316505576914944221576191068287835267365899358701572004661550277101672620106258300448643160203798401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P04LogP3 * (q11EdgeS005G028082P04LogY ^ 2)) = q11EdgeS005G028082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P04LogY ^ 2) 3 q11EdgeS005G028082P04LogP3 q11EdgeS005G028082P04LogP4 q11EdgeS005G028082P04LogP3_exact hBridge19
theorem q11EdgeS005G028082P04LogP5_exact : (q11EdgeS005G028082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G028082P04LogP5 := by
  have hBridge1 : q11EdgeS005G028082P04LogP5 = N3.frac (4186425282576641803965031840348330057024217234165505547519444115205128097090297074348810588756337549153693662049) (1334985991494388860354427757809454546289957810544630727248317968251532523135033057884924865780731883558286365367136765148001) := by simp only [q11EdgeS005G028082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P04LogP4 = N3.frac (198369398120286346302053166656260139956220245348995847678279210891893878141846860073740161) (316505576914944221576191068287835267365899358701572004661550277101672620106258300448643160203798401) := by simp only [q11EdgeS005G028082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P04LogY = N3.frac (-145272809103) (2053750446449) := by simp only [q11EdgeS005G028082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2053750446449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2053750446449 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4217890896289466816709601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-145272809103 : Int) * (-145272809103 : Int) * (4217890896289466816709601 : Int) = (21104189064676679664609 : Int) * 2053750446449 * 2053750446449 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogY) = N3.frac (21104189064676679664609) (4217890896289466816709601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P04LogY ^ 2) = (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogY) := pow_two q11EdgeS005G028082P04LogY
  have hBridge10 : (q11EdgeS005G028082P04LogY ^ 2) = N3.frac (21104189064676679664609) (4217890896289466816709601) := hBridge9.trans hBridge8
  have hInt11 : (316505576914944221576191068287835267365899358701572004661550277101672620106258300448643160203798401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4217890896289466816709601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1334985991494388860354427757809454546289957810544630727248317968251532523135033057884924865780731883558286365367136765148001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (198369398120286346302053166656260139956220245348995847678279210891893878141846860073740161 : Int) * (21104189064676679664609 : Int) * (1334985991494388860354427757809454546289957810544630727248317968251532523135033057884924865780731883558286365367136765148001 : Int) = (4186425282576641803965031840348330057024217234165505547519444115205128097090297074348810588756337549153693662049 : Int) * 316505576914944221576191068287835267365899358701572004661550277101672620106258300448643160203798401 * 4217890896289466816709601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P04LogP4 * (q11EdgeS005G028082P04LogY ^ 2)) = N3.frac (4186425282576641803965031840348330057024217234165505547519444115205128097090297074348810588756337549153693662049) (1334985991494388860354427757809454546289957810544630727248317968251532523135033057884924865780731883558286365367136765148001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1334985991494388860354427757809454546289957810544630727248317968251532523135033057884924865780731883558286365367136765148001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1334985991494388860354427757809454546289957810544630727248317968251532523135033057884924865780731883558286365367136765148001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4186425282576641803965031840348330057024217234165505547519444115205128097090297074348810588756337549153693662049 : Int) * 1334985991494388860354427757809454546289957810544630727248317968251532523135033057884924865780731883558286365367136765148001 = (4186425282576641803965031840348330057024217234165505547519444115205128097090297074348810588756337549153693662049 : Int) * 1334985991494388860354427757809454546289957810544630727248317968251532523135033057884924865780731883558286365367136765148001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P04LogP4 * (q11EdgeS005G028082P04LogY ^ 2)) = q11EdgeS005G028082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P04LogY ^ 2) 4 q11EdgeS005G028082P04LogP4 q11EdgeS005G028082P04LogP5 q11EdgeS005G028082P04LogP4_exact hBridge19
theorem q11EdgeS005G028082P04LogP6_exact : (q11EdgeS005G028082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G028082P04LogP6 := by
  have hBridge1 : q11EdgeS005G028082P04LogP6 = N3.frac (88351110668639942557208656830735607612203895753156370504597056733363606859115302574959307961697427351819650557005132111164846311723841) (5630825260198150354482547392777265897773707858900916201837125324433971619690659198693465694290406432082404528009148889208524824093713233920602657601) := by simp only [q11EdgeS005G028082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P04LogP5 = N3.frac (4186425282576641803965031840348330057024217234165505547519444115205128097090297074348810588756337549153693662049) (1334985991494388860354427757809454546289957810544630727248317968251532523135033057884924865780731883558286365367136765148001) := by simp only [q11EdgeS005G028082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P04LogY = N3.frac (-145272809103) (2053750446449) := by simp only [q11EdgeS005G028082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2053750446449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2053750446449 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4217890896289466816709601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-145272809103 : Int) * (-145272809103 : Int) * (4217890896289466816709601 : Int) = (21104189064676679664609 : Int) * 2053750446449 * 2053750446449 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogY) = N3.frac (21104189064676679664609) (4217890896289466816709601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P04LogY ^ 2) = (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogY) := pow_two q11EdgeS005G028082P04LogY
  have hBridge10 : (q11EdgeS005G028082P04LogY ^ 2) = N3.frac (21104189064676679664609) (4217890896289466816709601) := hBridge9.trans hBridge8
  have hInt11 : (1334985991494388860354427757809454546289957810544630727248317968251532523135033057884924865780731883558286365367136765148001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4217890896289466816709601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5630825260198150354482547392777265897773707858900916201837125324433971619690659198693465694290406432082404528009148889208524824093713233920602657601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4186425282576641803965031840348330057024217234165505547519444115205128097090297074348810588756337549153693662049 : Int) * (21104189064676679664609 : Int) * (5630825260198150354482547392777265897773707858900916201837125324433971619690659198693465694290406432082404528009148889208524824093713233920602657601 : Int) = (88351110668639942557208656830735607612203895753156370504597056733363606859115302574959307961697427351819650557005132111164846311723841 : Int) * 1334985991494388860354427757809454546289957810544630727248317968251532523135033057884924865780731883558286365367136765148001 * 4217890896289466816709601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P04LogP5 * (q11EdgeS005G028082P04LogY ^ 2)) = N3.frac (88351110668639942557208656830735607612203895753156370504597056733363606859115302574959307961697427351819650557005132111164846311723841) (5630825260198150354482547392777265897773707858900916201837125324433971619690659198693465694290406432082404528009148889208524824093713233920602657601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5630825260198150354482547392777265897773707858900916201837125324433971619690659198693465694290406432082404528009148889208524824093713233920602657601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5630825260198150354482547392777265897773707858900916201837125324433971619690659198693465694290406432082404528009148889208524824093713233920602657601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (88351110668639942557208656830735607612203895753156370504597056733363606859115302574959307961697427351819650557005132111164846311723841 : Int) * 5630825260198150354482547392777265897773707858900916201837125324433971619690659198693465694290406432082404528009148889208524824093713233920602657601 = (88351110668639942557208656830735607612203895753156370504597056733363606859115302574959307961697427351819650557005132111164846311723841 : Int) * 5630825260198150354482547392777265897773707858900916201837125324433971619690659198693465694290406432082404528009148889208524824093713233920602657601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P04LogP5 * (q11EdgeS005G028082P04LogY ^ 2)) = q11EdgeS005G028082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P04LogY ^ 2) 5 q11EdgeS005G028082P04LogP5 q11EdgeS005G028082P04LogP6 q11EdgeS005G028082P04LogP5_exact hBridge19
def q11EdgeS005G028082P04LogPositive : QI := ⟨((-155808946459 : Rat) / 1099511627776), ((-155808946457 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G028082P04LogPositive_exact : logPos q11EdgeS005G028082P04LogArgument q11EdgeS005G028082P04LogK = q11EdgeS005G028082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G028082P04LogArgument q11EdgeS005G028082P04LogK q11EdgeS005G028082P04LogDown q11EdgeS005G028082P04LogUp q11EdgeS005G028082P04LogY q11EdgeS005G028082P04LogH0 q11EdgeS005G028082P04LogP6 q11EdgeS005G028082P04LogPositive
    q11EdgeS005G028082P04LogDown_exact q11EdgeS005G028082P04LogUp_exact q11EdgeS005G028082P04LogY_exact q11EdgeS005G028082P04LogH0_exact q11EdgeS005G028082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P04LogDown = N3.frac (954238818673) (1099511627776) := by simp only [q11EdgeS005G028082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082P04LogUp = N3.frac (477119409337) (549755813888) := by simp only [q11EdgeS005G028082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G028082P04LogY = N3.frac (-145272809103) (2053750446449) := by simp only [q11EdgeS005G028082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G028082P04LogH0 = N3.frac (514829403902489589198331959979291526352103858905892298859860423562782583394410104232271143122934015039866439454348420633901452) (513969606725339711236454686756640000321633757059682829990602417776840021406987727285696073325581775169940250666347654581980385) := by simp only [q11EdgeS005G028082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G028082P04LogP6 = N3.frac (88351110668639942557208656830735607612203895753156370504597056733363606859115302574959307961697427351819650557005132111164846311723841) (5630825260198150354482547392777265897773707858900916201837125324433971619690659198693465694290406432082404528009148889208524824093713233920602657601) := by simp only [q11EdgeS005G028082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (954238818673 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G028082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2053750446449 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-145272809103 : Int) * 1 < (0 : Int) * 2053750446449 := by decide +kernel
  have hBridge16 : q11EdgeS005G028082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G028082P04LogY) = N3.frac (145272809103) (2053750446449) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-145272809103) (2053750446449))
  have hInt18 : (2053750446449 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (513969606725339711236454686756640000321633757059682829990602417776840021406987727285696073325581775169940250666347654581980385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1055565309273383384873057554730407848475726832154392817631539481983644008017051762041262169564139810887922732650666465337986256164310902865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-145272809103 : Int) * (514829403902489589198331959979291526352103858905892298859860423562782583394410104232271143122934015039866439454348420633901452 : Int) * (1055565309273383384873057554730407848475726832154392817631539481983644008017051762041262169564139810887922732650666465337986256164310902865 : Int) = (-74790713713737653318054169628095453740934677857265338374146327861460837372949316829429058147033584428151848193467865593998311886510517556 : Int) * 2053750446449 * 513969606725339711236454686756640000321633757059682829990602417776840021406987727285696073325581775169940250666347654581980385 := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogH0) = N3.frac (-74790713713737653318054169628095453740934677857265338374146327861460837372949316829429058147033584428151848193467865593998311886510517556) (1055565309273383384873057554730407848475726832154392817631539481983644008017051762041262169564139810887922732650666465337986256164310902865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1055565309273383384873057554730407848475726832154392817631539481983644008017051762041262169564139810887922732650666465337986256164310902865 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1055565309273383384873057554730407848475726832154392817631539481983644008017051762041262169564139810887922732650666465337986256164310902865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-74790713713737653318054169628095453740934677857265338374146327861460837372949316829429058147033584428151848193467865593998311886510517556 : Int) * (1055565309273383384873057554730407848475726832154392817631539481983644008017051762041262169564139810887922732650666465337986256164310902865 : Int) = (-149581427427475306636108339256190907481869355714530676748292655722921674745898633658858116294067168856303696386935731187996623773021035112 : Int) * 1 * 1055565309273383384873057554730407848475726832154392817631539481983644008017051762041262169564139810887922732650666465337986256164310902865 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogH0)) = N3.frac (-149581427427475306636108339256190907481869355714530676748292655722921674745898633658858116294067168856303696386935731187996623773021035112) (1055565309273383384873057554730407848475726832154392817631539481983644008017051762041262169564139810887922732650666465337986256164310902865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2053750446449 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5630825260198150354482547392777265897773707858900916201837125324433971619690659198693465694290406432082404528009148889208524824093713233920602657601 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11564309892008257880722559316295110795570335310391856547978133529039033182161886968591813767147987960146899496156208656368520295739162745978617278667189633308849 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (145272809103 : Int) * (88351110668639942557208656830735607612203895753156370504597056733363606859115302574959307961697427351819650557005132111164846311723841 : Int) * (11564309892008257880722559316295110795570335310391856547978133529039033182161886968591813767147987960146899496156208656368520295739162745978617278667189633308849 : Int) = (12835014034203357063754258860310490907712410200861197822022668006761592030331798766438147893512658399527106915051974176576546093207391184446924623 : Int) * 2053750446449 * 5630825260198150354482547392777265897773707858900916201837125324433971619690659198693465694290406432082404528009148889208524824093713233920602657601 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G028082P04LogY) * q11EdgeS005G028082P04LogP6) = N3.frac (12835014034203357063754258860310490907712410200861197822022668006761592030331798766438147893512658399527106915051974176576546093207391184446924623) (11564309892008257880722559316295110795570335310391856547978133529039033182161886968591813767147987960146899496156208656368520295739162745978617278667189633308849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2053750446449 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2053750446449 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4217890896289466816709601 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-145272809103 : Int) * (-145272809103 : Int) * (4217890896289466816709601 : Int) = (21104189064676679664609 : Int) * 2053750446449 * 2053750446449 := by decide +kernel
  have hBridge37 : (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogY) = N3.frac (21104189064676679664609) (4217890896289466816709601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G028082P04LogY ^ 2) = (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogY) := pow_two q11EdgeS005G028082P04LogY
  have hBridge39 : (q11EdgeS005G028082P04LogY ^ 2) = N3.frac (21104189064676679664609) (4217890896289466816709601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4217890896289466816709601 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4217890896289466816709601 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4217890896289466816709601 - (21104189064676679664609 : Int) * 1) * (4217890896289466816709601 : Int) = (4196786707224790137044992 : Int) * 1 * 4217890896289466816709601 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G028082P04LogY ^ 2)) = N3.frac (4196786707224790137044992) (4217890896289466816709601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (11564309892008257880722559316295110795570335310391856547978133529039033182161886968591813767147987960146899496156208656368520295739162745978617278667189633308849 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4217890896289466816709601 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (11506447944327688023588093620967446825351539130327117751650654519984736056085856771325939048994316513898516044522368616910556076600330577648777754696004464017408 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4196786707224790137044992 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (12835014034203357063754258860310490907712410200861197822022668006761592030331798766438147893512658399527106915051974176576546093207391184446924623 : Int) * 4217890896289466816709601 * (11506447944327688023588093620967446825351539130327117751650654519984736056085856771325939048994316513898516044522368616910556076600330577648777754696004464017408 : Int) = (12835014034203357063754258860310490907712410200861197822022668006761592030331798766438147893512658399527106915051974176576546093207391184446924623 : Int) * 11564309892008257880722559316295110795570335310391856547978133529039033182161886968591813767147987960146899496156208656368520295739162745978617278667189633308849 * (4196786707224790137044992 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G028082P04LogY) * q11EdgeS005G028082P04LogP6) / ((1 : Rat) - (q11EdgeS005G028082P04LogY ^ 2))) = N3.frac (12835014034203357063754258860310490907712410200861197822022668006761592030331798766438147893512658399527106915051974176576546093207391184446924623) (11506447944327688023588093620967446825351539130327117751650654519984736056085856771325939048994316513898516044522368616910556076600330577648777754696004464017408) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (11506447944327688023588093620967446825351539130327117751650654519984736056085856771325939048994316513898516044522368616910556076600330577648777754696004464017408 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (5753223972163844011794046810483723412675769565163558875825327259992368028042928385662969524497158256949258022261184308455278038300165288824388877348002232008704 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (12835014034203357063754258860310490907712410200861197822022668006761592030331798766438147893512658399527106915051974176576546093207391184446924623 : Int) * (5753223972163844011794046810483723412675769565163558875825327259992368028042928385662969524497158256949258022261184308455278038300165288824388877348002232008704 : Int) = (12835014034203357063754258860310490907712410200861197822022668006761592030331798766438147893512658399527106915051974176576546093207391184446924623 : Int) * 1 * 11506447944327688023588093620967446825351539130327117751650654519984736056085856771325939048994316513898516044522368616910556076600330577648777754696004464017408 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G028082P04LogY) * q11EdgeS005G028082P04LogP6) / ((1 : Rat) - (q11EdgeS005G028082P04LogY ^ 2)))) = N3.frac (12835014034203357063754258860310490907712410200861197822022668006761592030331798766438147893512658399527106915051974176576546093207391184446924623) (5753223972163844011794046810483723412675769565163558875825327259992368028042928385662969524497158256949258022261184308455278038300165288824388877348002232008704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G028082P04LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G028082P04LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G028082P04LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G028082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((477119409337 : Int) * 1099511627776 - (954238818673 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G028082P04LogUp - q11EdgeS005G028082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (954238818673 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (954238818673 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (954238818673 : Int) = (1 : Int) * 1099511627776 * (954238818673 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G028082P04LogUp - q11EdgeS005G028082P04LogDown) / q11EdgeS005G028082P04LogDown) = N3.frac (1) (954238818673) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1055565309273383384873057554730407848475726832154392817631539481983644008017051762041262169564139810887922732650666465337986256164310902865 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (5753223972163844011794046810483723412675769565163558875825327259992368028042928385662969524497158256949258022261184308455278038300165288824388877348002232008704 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (316427318469011420648672574576604787697167326083995738170392999299580241542361061211463323847343704132209191224365136965040292106509090885341388254140122760478720 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-149581427427475306636108339256190907481869355714530676748292655722921674745898633658858116294067168856303696386935731187996623773021035112 : Int) * 5753223972163844011794046810483723412675769565163558875825327259992368028042928385662969524497158256949258022261184308455278038300165288824388877348002232008704 - (12835014034203357063754258860310490907712410200861197822022668006761592030331798766438147893512658399527106915051974176576546093207391184446924623 : Int) * 1055565309273383384873057554730407848475726832154392817631539481983644008017051762041262169564139810887922732650666465337986256164310902865) * (316427318469011420648672574576604787697167326083995738170392999299580241542361061211463323847343704132209191224365136965040292106509090885341388254140122760478720 : Int) = (-44840096162524848999484457165202295034136572374443860590957043955376264431031341100536254056107596653287313317238339447931617325956912540071344668479719777694201 : Int) * 1055565309273383384873057554730407848475726832154392817631539481983644008017051762041262169564139810887922732650666465337986256164310902865 * 5753223972163844011794046810483723412675769565163558875825327259992368028042928385662969524497158256949258022261184308455278038300165288824388877348002232008704 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082P04LogY) * q11EdgeS005G028082P04LogP6) / ((1 : Rat) - (q11EdgeS005G028082P04LogY ^ 2))))) = N3.frac (-44840096162524848999484457165202295034136572374443860590957043955376264431031341100536254056107596653287313317238339447931617325956912540071344668479719777694201) (316427318469011420648672574576604787697167326083995738170392999299580241542361061211463323847343704132209191224365136965040292106509090885341388254140122760478720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G028082P04LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (316427318469011420648672574576604787697167326083995738170392999299580241542361061211463323847343704132209191224365136965040292106509090885341388254140122760478720 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (316427318469011420648672574576604787697167326083995738170392999299580241542361061211463323847343704132209191224365136965040292106509090885341388254140122760478720 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-44840096162524848999484457165202295034136572374443860590957043955376264431031341100536254056107596653287313317238339447931617325956912540071344668479719777694201 : Int) * 1 + (0 : Int) * 316427318469011420648672574576604787697167326083995738170392999299580241542361061211463323847343704132209191224365136965040292106509090885341388254140122760478720) * (316427318469011420648672574576604787697167326083995738170392999299580241542361061211463323847343704132209191224365136965040292106509090885341388254140122760478720 : Int) = (-44840096162524848999484457165202295034136572374443860590957043955376264431031341100536254056107596653287313317238339447931617325956912540071344668479719777694201 : Int) * 316427318469011420648672574576604787697167326083995738170392999299580241542361061211463323847343704132209191224365136965040292106509090885341388254140122760478720 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082P04LogY) * q11EdgeS005G028082P04LogP6) / ((1 : Rat) - (q11EdgeS005G028082P04LogY ^ 2))))) + ((q11EdgeS005G028082P04LogK : Rat) * L2.lo)) = N3.frac (-44840096162524848999484457165202295034136572374443860590957043955376264431031341100536254056107596653287313317238339447931617325956912540071344668479719777694201) (316427318469011420648672574576604787697167326083995738170392999299580241542361061211463323847343704132209191224365136965040292106509090885341388254140122760478720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1055565309273383384873057554730407848475726832154392817631539481983644008017051762041262169564139810887922732650666465337986256164310902865 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5753223972163844011794046810483723412675769565163558875825327259992368028042928385662969524497158256949258022261184308455278038300165288824388877348002232008704 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (45203902638430202949810367796657826813881046583427962595770428471368605934623008744494760549620529161744170174909305280720041729501298697905912607734303251496960 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-149581427427475306636108339256190907481869355714530676748292655722921674745898633658858116294067168856303696386935731187996623773021035112 : Int) * 5753223972163844011794046810483723412675769565163558875825327259992368028042928385662969524497158256949258022261184308455278038300165288824388877348002232008704 + (12835014034203357063754258860310490907712410200861197822022668006761592030331798766438147893512658399527106915051974176576546093207391184446924623 : Int) * 1055565309273383384873057554730407848475726832154392817631539481983644008017051762041262169564139810887922732650666465337986256164310902865) * (45203902638430202949810367796657826813881046583427962595770428471368605934623008744494760549620529161744170174909305280720041729501298697905912607734303251496960 : Int) = (-6405728023217633878277242113703611723665991174349144603690707031945120276792942475058988222606184065288432417830627352310137372685355588571584550778490087997953 : Int) * 1055565309273383384873057554730407848475726832154392817631539481983644008017051762041262169564139810887922732650666465337986256164310902865 * 5753223972163844011794046810483723412675769565163558875825327259992368028042928385662969524497158256949258022261184308455278038300165288824388877348002232008704 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082P04LogY) * q11EdgeS005G028082P04LogP6) / ((1 : Rat) - (q11EdgeS005G028082P04LogY ^ 2))))) = N3.frac (-6405728023217633878277242113703611723665991174349144603690707031945120276792942475058988222606184065288432417830627352310137372685355588571584550778490087997953) (45203902638430202949810367796657826813881046583427962595770428471368605934623008744494760549620529161744170174909305280720041729501298697905912607734303251496960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (45203902638430202949810367796657826813881046583427962595770428471368605934623008744494760549620529161744170174909305280720041729501298697905912607734303251496960 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (954238818673 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (316427318469011420648672574576604787697167326083995738170392999299580241542361061211463323847343704132209191224365136965040292106509090885341388254140122760478720 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-6405728023217633878277242113703611723665991174349144603690707031945120276792942475058988222606184065288432417830627352310137372685355588571584550778490087997953 : Int) * 954238818673 + (1 : Int) * 45203902638430202949810367796657826813881046583427962595770428471368605934623008744494760549620529161744170174909305280720041729501298697905912607734303251496960) * (316427318469011420648672574576604787697167326083995738170392999299580241542361061211463323847343704132209191224365136965040292106509090885341388254140122760478720 : Int) = (-44840096162191835338962679186413085435054005379780608691650150256797848483598412111509221164858592120866159299698212971406376366376053248423623971184733366849031 : Int) * 45203902638430202949810367796657826813881046583427962595770428471368605934623008744494760549620529161744170174909305280720041729501298697905912607734303251496960 * 954238818673 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082P04LogY) * q11EdgeS005G028082P04LogP6) / ((1 : Rat) - (q11EdgeS005G028082P04LogY ^ 2))))) + ((q11EdgeS005G028082P04LogUp - q11EdgeS005G028082P04LogDown) / q11EdgeS005G028082P04LogDown)) = N3.frac (-44840096162191835338962679186413085435054005379780608691650150256797848483598412111509221164858592120866159299698212971406376366376053248423623971184733366849031) (316427318469011420648672574576604787697167326083995738170392999299580241542361061211463323847343704132209191224365136965040292106509090885341388254140122760478720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G028082P04LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (316427318469011420648672574576604787697167326083995738170392999299580241542361061211463323847343704132209191224365136965040292106509090885341388254140122760478720 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (316427318469011420648672574576604787697167326083995738170392999299580241542361061211463323847343704132209191224365136965040292106509090885341388254140122760478720 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-44840096162191835338962679186413085435054005379780608691650150256797848483598412111509221164858592120866159299698212971406376366376053248423623971184733366849031 : Int) * 1 + (0 : Int) * 316427318469011420648672574576604787697167326083995738170392999299580241542361061211463323847343704132209191224365136965040292106509090885341388254140122760478720) * (316427318469011420648672574576604787697167326083995738170392999299580241542361061211463323847343704132209191224365136965040292106509090885341388254140122760478720 : Int) = (-44840096162191835338962679186413085435054005379780608691650150256797848483598412111509221164858592120866159299698212971406376366376053248423623971184733366849031 : Int) * 316427318469011420648672574576604787697167326083995738170392999299580241542361061211463323847343704132209191224365136965040292106509090885341388254140122760478720 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082P04LogY) * q11EdgeS005G028082P04LogP6) / ((1 : Rat) - (q11EdgeS005G028082P04LogY ^ 2))))) + ((q11EdgeS005G028082P04LogUp - q11EdgeS005G028082P04LogDown) / q11EdgeS005G028082P04LogDown)) + ((q11EdgeS005G028082P04LogK : Rat) * L2.hi)) = N3.frac (-44840096162191835338962679186413085435054005379780608691650150256797848483598412111509221164858592120866159299698212971406376366376053248423623971184733366849031) (316427318469011420648672574576604787697167326083995738170392999299580241542361061211463323847343704132209191224365136965040292106509090885341388254140122760478720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (316427318469011420648672574576604787697167326083995738170392999299580241542361061211463323847343704132209191224365136965040292106509090885341388254140122760478720 : Nat) := by decide +kernel
  have hInt114 : (-155808946459 : Int) * 316427318469011420648672574576604787697167326083995738170392999299580241542361061211463323847343704132209191224365136965040292106509090885341388254140122760478720 ≤ (-44840096162524848999484457165202295034136572374443860590957043955376264431031341100536254056107596653287313317238339447931617325956912540071344668479719777694201 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-44840096162524848999484457165202295034136572374443860590957043955376264431031341100536254056107596653287313317238339447931617325956912540071344668479719777694201 : Int) * 1099511627776 < ((-155808946459 : Int)+1) * 316427318469011420648672574576604787697167326083995738170392999299580241542361061211463323847343704132209191224365136965040292106509090885341388254140122760478720 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082P04LogY) * q11EdgeS005G028082P04LogP6) / ((1 : Rat) - (q11EdgeS005G028082P04LogY ^ 2))))) + ((q11EdgeS005G028082P04LogK : Rat) * L2.lo))) = N3.frac (-155808946459) 1099511627776 := root129_rdn_cert (-155808946459 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (316427318469011420648672574576604787697167326083995738170392999299580241542361061211463323847343704132209191224365136965040292106509090885341388254140122760478720 : Nat) := by decide +kernel
  have hInt118 : ((-155808946457 : Int)-1) * 316427318469011420648672574576604787697167326083995738170392999299580241542361061211463323847343704132209191224365136965040292106509090885341388254140122760478720 < (-44840096162191835338962679186413085435054005379780608691650150256797848483598412111509221164858592120866159299698212971406376366376053248423623971184733366849031 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-44840096162191835338962679186413085435054005379780608691650150256797848483598412111509221164858592120866159299698212971406376366376053248423623971184733366849031 : Int) * 1099511627776 ≤ (-155808946457 : Int) * 316427318469011420648672574576604787697167326083995738170392999299580241542361061211463323847343704132209191224365136965040292106509090885341388254140122760478720 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082P04LogY) * q11EdgeS005G028082P04LogP6) / ((1 : Rat) - (q11EdgeS005G028082P04LogY ^ 2))))) + ((q11EdgeS005G028082P04LogUp - q11EdgeS005G028082P04LogDown) / q11EdgeS005G028082P04LogDown)) + ((q11EdgeS005G028082P04LogK : Rat) * L2.hi))) = N3.frac (-155808946457) 1099511627776 := root129_rup_cert (-155808946457 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G028082P04LogPositive.lo = N3.frac (-155808946459) (1099511627776) := by simp only [q11EdgeS005G028082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G028082P04LogPositive.hi = N3.frac (-155808946457) (1099511627776) := by simp only [q11EdgeS005G028082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-155808946459 : Int) * 1099511627776 = (-155808946459 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082P04LogY) * q11EdgeS005G028082P04LogP6) / ((1 : Rat) - (q11EdgeS005G028082P04LogY ^ 2))))) + ((q11EdgeS005G028082P04LogK : Rat) * L2.lo))) = q11EdgeS005G028082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-155808946457 : Int) * 1099511627776 = (-155808946457 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G028082P04LogY * q11EdgeS005G028082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082P04LogY) * q11EdgeS005G028082P04LogP6) / ((1 : Rat) - (q11EdgeS005G028082P04LogY ^ 2))))) + ((q11EdgeS005G028082P04LogUp - q11EdgeS005G028082P04LogDown) / q11EdgeS005G028082P04LogDown)) + ((q11EdgeS005G028082P04LogK : Rat) * L2.hi))) = q11EdgeS005G028082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G028082P04LogValue : QI := ⟨((-155808946459 : Rat) / 1099511627776), ((-155808946457 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G028082P04LogValue_exact : logI q11EdgeS005G028082P04LogArgument = q11EdgeS005G028082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G028082P04LogArgument q11EdgeS005G028082P04LogK q11EdgeS005G028082P04LogPositive q11EdgeS005G028082P04LogValue q11EdgeS005G028082P04LogK_exact q11EdgeS005G028082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P04LogArgument = N3.frac (225347980587641500659328695423184512853952921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (259654837031674863180278301880710348025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 259654837031674863180278301880710348025000000 < (225347980587641500659328695423184512853952921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G028082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082P04LogPositive.lo = N3.frac (-155808946459) (1099511627776) := by simp only [q11EdgeS005G028082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G028082P04LogPositive.hi = N3.frac (-155808946457) (1099511627776) := by simp only [q11EdgeS005G028082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G028082P04LogValue.lo = N3.frac (-155808946459) (1099511627776) := by simp only [q11EdgeS005G028082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G028082P04LogValue.hi = N3.frac (-155808946457) (1099511627776) := by simp only [q11EdgeS005G028082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-155808946459 : Int) * 1099511627776 = (-155808946459 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G028082P04LogPositive.lo = q11EdgeS005G028082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-155808946457 : Int) * 1099511627776 = (-155808946457 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G028082P04LogPositive.hi = q11EdgeS005G028082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G028082P04AtanMagnitude : Rat := ((11309900765242541278661 : Rat) / 9870872568725000000000)
def q11EdgeS005G028082P04AtanReduced : Rat := ((9870872568725000000000 : Rat) / 11309900765242541278661)
def q11EdgeS005G028082P04AtanRatio : Rat := ((5553787979172376164017 : Rat) / 74852220767145165114644)
def q11EdgeS005G028082P04AtanDown : Rat := ((81580137485 : Rat) / 1099511627776)
def q11EdgeS005G028082P04AtanUp : Rat := ((40790068743 : Rat) / 549755813888)
def q11EdgeS005G028082P04AtanIndex : Nat := 3
theorem q11EdgeS005G028082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G028082P04AtanArgument = q11EdgeS005G028082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G028082P04AtanArgument = N3.frac (-11309900765242541278661) (9870872568725000000000) := by simp only [q11EdgeS005G028082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-11309900765242541278661 : Int) * 1 < (0 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G028082P04AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G028082P04AtanArgument) = N3.frac (11309900765242541278661) (9870872568725000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-11309900765242541278661) (9870872568725000000000))
  have hBridge8 : q11EdgeS005G028082P04AtanMagnitude = N3.frac (11309900765242541278661) (9870872568725000000000) := by simp only [q11EdgeS005G028082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (11309900765242541278661 : Int) * 9870872568725000000000 = (11309900765242541278661 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G028082P04AtanArgument) = q11EdgeS005G028082P04AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G028082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G028082P04AtanMagnitude = q11EdgeS005G028082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G028082P04AtanMagnitude = N3.frac (11309900765242541278661) (9870872568725000000000) := by simp only [q11EdgeS005G028082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 9870872568725000000000 < (11309900765242541278661 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G028082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (11309900765242541278661 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11309900765242541278661 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 9870872568725000000000 * (11309900765242541278661 : Int) = (9870872568725000000000 : Int) * 1 * (11309900765242541278661 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G028082P04AtanMagnitude) = N3.frac (9870872568725000000000) (11309900765242541278661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G028082P04AtanReduced = N3.frac (9870872568725000000000) (11309900765242541278661) := by simp only [q11EdgeS005G028082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (11309900765242541278661 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11309900765242541278661 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9870872568725000000000 : Int) * 11309900765242541278661 = (9870872568725000000000 : Int) * 11309900765242541278661 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G028082P04AtanMagnitude) = q11EdgeS005G028082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G028082P04AtanIndex_exact : atIdx q11EdgeS005G028082P04AtanReduced = q11EdgeS005G028082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G028082P04AtanReduced = N3.frac (9870872568725000000000) (11309900765242541278661) := by simp only [q11EdgeS005G028082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (11309900765242541278661 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 11309900765242541278661 ≤ (9870872568725000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G028082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (11309900765242541278661 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 11309900765242541278661 ≤ (9870872568725000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G028082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (11309900765242541278661 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 11309900765242541278661 ≤ (9870872568725000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G028082P04AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G028082P04AtanIndex]
theorem q11EdgeS005G028082P04AtanRatio_exact : (q11EdgeS005G028082P04AtanReduced - (q11EdgeS005G028082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G028082P04AtanReduced * ((q11EdgeS005G028082P04AtanIndex : Rat) / 4)) = q11EdgeS005G028082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G028082P04AtanReduced = N3.frac (9870872568725000000000) (11309900765242541278661) := by simp only [q11EdgeS005G028082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G028082P04AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G028082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G028082P04AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G028082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11309900765242541278661 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (45239603060970165114644 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((9870872568725000000000 : Int) * 4 - (3 : Int) * 11309900765242541278661) * (45239603060970165114644 : Int) = (5553787979172376164017 : Int) * 11309900765242541278661 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G028082P04AtanReduced - ((q11EdgeS005G028082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (5553787979172376164017) (45239603060970165114644) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11309900765242541278661 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11309900765242541278661 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9870872568725000000000 : Int) * (3 : Int) * (11309900765242541278661 : Int) = (7403154426543750000000 : Int) * 11309900765242541278661 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082P04AtanReduced * ((q11EdgeS005G028082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (7403154426543750000000) (11309900765242541278661) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11309900765242541278661 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11309900765242541278661 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 11309900765242541278661 + (7403154426543750000000 : Int) * 1) * (11309900765242541278661 : Int) = (18713055191786291278661 : Int) * 1 * 11309900765242541278661 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G028082P04AtanReduced * ((q11EdgeS005G028082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (18713055191786291278661) (11309900765242541278661) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (45239603060970165114644 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (11309900765242541278661 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (74852220767145165114644 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (18713055191786291278661 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5553787979172376164017 : Int) * 11309900765242541278661 * (74852220767145165114644 : Int) = (5553787979172376164017 : Int) * 45239603060970165114644 * (18713055191786291278661 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G028082P04AtanReduced - ((q11EdgeS005G028082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G028082P04AtanReduced * ((q11EdgeS005G028082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5553787979172376164017) (74852220767145165114644) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G028082P04AtanRatio = N3.frac (5553787979172376164017) (74852220767145165114644) := by simp only [q11EdgeS005G028082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (74852220767145165114644 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (74852220767145165114644 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (5553787979172376164017 : Int) * 74852220767145165114644 = (5553787979172376164017 : Int) * 74852220767145165114644 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G028082P04AtanReduced - ((q11EdgeS005G028082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G028082P04AtanReduced * ((q11EdgeS005G028082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G028082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G028082P04AtanDown_exact : rdn q11EdgeS005G028082P04AtanRatio = q11EdgeS005G028082P04AtanDown := by
  have hBridge1 : q11EdgeS005G028082P04AtanRatio = N3.frac (5553787979172376164017) (74852220767145165114644) := by simp only [q11EdgeS005G028082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (74852220767145165114644 : Nat) := by decide +kernel
  have hInt3 : (81580137485 : Int) * 74852220767145165114644 ≤ (5553787979172376164017 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (5553787979172376164017 : Int) * 1099511627776 < ((81580137485 : Int)+1) * 74852220767145165114644 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G028082P04AtanRatio) = N3.frac (81580137485) 1099511627776 := root129_rdn_cert (81580137485 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G028082P04AtanDown = N3.frac (81580137485) (1099511627776) := by simp only [q11EdgeS005G028082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (81580137485 : Int) * 1099511627776 = (81580137485 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G028082P04AtanRatio) = q11EdgeS005G028082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G028082P04AtanUp_exact : rup q11EdgeS005G028082P04AtanRatio = q11EdgeS005G028082P04AtanUp := by
  have hBridge1 : q11EdgeS005G028082P04AtanRatio = N3.frac (5553787979172376164017) (74852220767145165114644) := by simp only [q11EdgeS005G028082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (74852220767145165114644 : Nat) := by decide +kernel
  have hInt3 : ((81580137486 : Int)-1) * 74852220767145165114644 < (5553787979172376164017 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (5553787979172376164017 : Int) * 1099511627776 ≤ (81580137486 : Int) * 74852220767145165114644 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G028082P04AtanRatio) = N3.frac (81580137486) 1099511627776 := root129_rup_cert (81580137486 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G028082P04AtanUp = N3.frac (40790068743) (549755813888) := by simp only [q11EdgeS005G028082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (81580137486 : Int) * 549755813888 = (40790068743 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G028082P04AtanRatio) = q11EdgeS005G028082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G028082P04AtanH0 : Rat := ((23197742193960765386014550332686013938862440802554491474520060490793102956711716531964561367235573988788767114438538417709 : Rat) / (9 * 2 ^ 400))
def q11EdgeS005G028082P04AtanH1 : Rat := ((6386877908324264267903736054625021189561574291082112173715410106038800401221710074678188960567323 : Rat) / (9 * 2 ^ 320))
def q11EdgeS005G028082P04AtanH2 : Rat := ((15839360946065844082884314168566650530353928133829562171091167826733142609 : Rat) / (45 * 2 ^ 240))
def q11EdgeS005G028082P04AtanH3 : Rat := ((13097447908191266252929723975182540027708101017709 : Rat) / (63 * 2 ^ 160))
def q11EdgeS005G028082P04AtanH4 : Rat := ((1203480558752025218421901 : Rat) / (9 * 2 ^ 80))
def q11EdgeS005G028082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G028082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G028082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G028082P04AtanP1 : Rat := ((6655318832071502125225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G028082P04AtanP2 : Rat := ((44293268756525583105081042028311691581300625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G028082P04AtanP3 : Rat := ((294785825689308998978280566176301927147687739182647735557120765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G028082P04AtanP4 : Rat := ((1961893657137805374990211405041428861961820095660102557871696660697188684124166625390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G028082P04AtanP5 : Rat := ((13057027802870866897273976354637629424235325190443645324103682757858798963025250289365815050247446133291015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G028082P04AtanP6 : Rat := ((86898683027327669362620083635935716711393665728192398031871681880200907970960113138652089831968056504354260986127766240586181640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G028082P04AtanH6_exact : hsum (-q11EdgeS005G028082P04AtanDown ^ 2) 6 0 = q11EdgeS005G028082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G028082P04AtanDown = N3.frac (81580137485) (1099511627776) := by simp only [q11EdgeS005G028082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (81580137485 : Int) * (81580137485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6655318832071502125225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanDown) = N3.frac (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P04AtanDown ^ 2) = (q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanDown) := pow_two q11EdgeS005G028082P04AtanDown
  have hBridge8 : (q11EdgeS005G028082P04AtanDown ^ 2) = N3.frac (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P04AtanDown ^ 2)) = N3.frac (-6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G028082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G028082P04AtanH5_exact : hsum (-q11EdgeS005G028082P04AtanDown ^ 2) 5 1 = q11EdgeS005G028082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G028082P04AtanDown = N3.frac (81580137485) (1099511627776) := by simp only [q11EdgeS005G028082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (81580137485 : Int) * (81580137485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6655318832071502125225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanDown) = N3.frac (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P04AtanDown ^ 2) = (q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanDown) := pow_two q11EdgeS005G028082P04AtanDown
  have hBridge8 : (q11EdgeS005G028082P04AtanDown ^ 2) = N3.frac (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P04AtanDown ^ 2)) = N3.frac (-6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-6655318832071502125225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P04AtanDown ^ 2)) * q11EdgeS005G028082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G028082P04AtanDown ^ 2)) * q11EdgeS005G028082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G028082P04AtanDown ^ 2)) * q11EdgeS005G028082P04AtanH6)) = q11EdgeS005G028082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P04AtanDown ^ 2) 5 0 q11EdgeS005G028082P04AtanH6 q11EdgeS005G028082P04AtanH5 q11EdgeS005G028082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_626578f75f17f1b8 : q11EdgeS005G028082P04AtanH4 = N3.frac (1203480558752025218421901) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G028082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P04AtanH4_exact : hsum (-q11EdgeS005G028082P04AtanDown ^ 2) 4 2 = q11EdgeS005G028082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G028082P04AtanDown = N3.frac (81580137485) (1099511627776) := by simp only [q11EdgeS005G028082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (81580137485 : Int) * (81580137485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6655318832071502125225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanDown) = N3.frac (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P04AtanDown ^ 2) = (q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanDown) := pow_two q11EdgeS005G028082P04AtanDown
  have hBridge8 : (q11EdgeS005G028082P04AtanDown ^ 2) = N3.frac (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P04AtanDown ^ 2)) = N3.frac (-6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P04AtanH4 = N3.frac (1203480558752025218421901) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_626578f75f17f1b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-6655318832071502125225 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-605028984733772920475 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P04AtanDown ^ 2)) * q11EdgeS005G028082P04AtanH5) = N3.frac (-605028984733772920475) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-605028984733772920475 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1203480558752025218421901 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G028082P04AtanDown ^ 2)) * q11EdgeS005G028082P04AtanH5)) = N3.frac (1203480558752025218421901) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1203480558752025218421901 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1203480558752025218421901 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G028082P04AtanDown ^ 2)) * q11EdgeS005G028082P04AtanH5)) = q11EdgeS005G028082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P04AtanDown ^ 2) 4 1 q11EdgeS005G028082P04AtanH5 q11EdgeS005G028082P04AtanH4 q11EdgeS005G028082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5623261a9a1f6037 : q11EdgeS005G028082P04AtanH3 = N3.frac (13097447908191266252929723975182540027708101017709) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G028082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P04AtanH3_exact : hsum (-q11EdgeS005G028082P04AtanDown ^ 2) 3 3 = q11EdgeS005G028082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G028082P04AtanDown = N3.frac (81580137485) (1099511627776) := by simp only [q11EdgeS005G028082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (81580137485 : Int) * (81580137485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6655318832071502125225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanDown) = N3.frac (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P04AtanDown ^ 2) = (q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanDown) := pow_two q11EdgeS005G028082P04AtanDown
  have hBridge8 : (q11EdgeS005G028082P04AtanDown ^ 2) = N3.frac (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P04AtanDown ^ 2)) = N3.frac (-6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P04AtanH3 = N3.frac (13097447908191266252929723975182540027708101017709) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5623261a9a1f6037
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P04AtanH4 = N3.frac (1203480558752025218421901) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_626578f75f17f1b8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-6655318832071502125225 : Int) * (1203480558752025218421901 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-8009546826694287271919931323429592742184552725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P04AtanDown ^ 2)) * q11EdgeS005G028082P04AtanH4) = N3.frac (-8009546826694287271919931323429592742184552725) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-8009546826694287271919931323429592742184552725 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13097447908191266252929723975182540027708101017709 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G028082P04AtanDown ^ 2)) * q11EdgeS005G028082P04AtanH4)) = N3.frac (13097447908191266252929723975182540027708101017709) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13097447908191266252929723975182540027708101017709 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13097447908191266252929723975182540027708101017709 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G028082P04AtanDown ^ 2)) * q11EdgeS005G028082P04AtanH4)) = q11EdgeS005G028082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P04AtanDown ^ 2) 3 2 q11EdgeS005G028082P04AtanH4 q11EdgeS005G028082P04AtanH3 q11EdgeS005G028082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ab84b92594e58ce5 : q11EdgeS005G028082P04AtanH2 = N3.frac (15839360946065844082884314168566650530353928133829562171091167826733142609) (((45 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G028082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P04AtanH2_exact : hsum (-q11EdgeS005G028082P04AtanDown ^ 2) 2 4 = q11EdgeS005G028082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G028082P04AtanDown = N3.frac (81580137485) (1099511627776) := by simp only [q11EdgeS005G028082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (81580137485 : Int) * (81580137485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6655318832071502125225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanDown) = N3.frac (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P04AtanDown ^ 2) = (q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanDown) := pow_two q11EdgeS005G028082P04AtanDown
  have hBridge8 : (q11EdgeS005G028082P04AtanDown ^ 2) = N3.frac (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P04AtanDown ^ 2)) = N3.frac (-6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P04AtanH2 = N3.frac (15839360946065844082884314168566650530353928133829562171091167826733142609) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ab84b92594e58ce5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P04AtanH3 = N3.frac (13097447908191266252929723975182540027708101017709) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5623261a9a1f6037
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-6655318832071502125225 : Int) * (13097447908191266252929723975182540027708101017709 : Int) * (((9 * 2 ^ 240 : Nat) : Int) : Int) = (-12452527387922976673072667623923222418685387610201690400657596980087075 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P04AtanDown ^ 2)) * q11EdgeS005G028082P04AtanH3) = N3.frac (-12452527387922976673072667623923222418685387610201690400657596980087075) (((9 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 240 : Nat) : Int) + (-12452527387922976673072667623923222418685387610201690400657596980087075 : Int) * 5) * (((45 * 2 ^ 240 : Nat) : Int) : Int) = (15839360946065844082884314168566650530353928133829562171091167826733142609 : Int) * 5 * ((9 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G028082P04AtanDown ^ 2)) * q11EdgeS005G028082P04AtanH3)) = N3.frac (15839360946065844082884314168566650530353928133829562171091167826733142609) (((45 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (15839360946065844082884314168566650530353928133829562171091167826733142609 : Int) * ((45 * 2 ^ 240 : Nat) : Int) = (15839360946065844082884314168566650530353928133829562171091167826733142609 : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G028082P04AtanDown ^ 2)) * q11EdgeS005G028082P04AtanH3)) = q11EdgeS005G028082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P04AtanDown ^ 2) 2 3 q11EdgeS005G028082P04AtanH3 q11EdgeS005G028082P04AtanH2 q11EdgeS005G028082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c29239a0edb20f3f : q11EdgeS005G028082P04AtanH1 = N3.frac (6386877908324264267903736054625021189561574291082112173715410106038800401221710074678188960567323) (((9 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G028082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P04AtanH1_exact : hsum (-q11EdgeS005G028082P04AtanDown ^ 2) 1 5 = q11EdgeS005G028082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G028082P04AtanDown = N3.frac (81580137485) (1099511627776) := by simp only [q11EdgeS005G028082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (81580137485 : Int) * (81580137485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6655318832071502125225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanDown) = N3.frac (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P04AtanDown ^ 2) = (q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanDown) := pow_two q11EdgeS005G028082P04AtanDown
  have hBridge8 : (q11EdgeS005G028082P04AtanDown ^ 2) = N3.frac (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P04AtanDown ^ 2)) = N3.frac (-6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P04AtanH1 = N3.frac (6386877908324264267903736054625021189561574291082112173715410106038800401221710074678188960567323) (((9 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c29239a0edb20f3f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P04AtanH2 = N3.frac (15839360946065844082884314168566650530353928133829562171091167826733142609) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ab84b92594e58ce5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-6655318832071502125225 : Int) * (15839360946065844082884314168566650530353928133829562171091167826733142609 : Int) * (((9 * 2 ^ 320 : Nat) : Int) : Int) = (-21083199438465979281329063883635154246539275987846136125714717427858776120211575390697300242405 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P04AtanDown ^ 2)) * q11EdgeS005G028082P04AtanH2) = N3.frac (-21083199438465979281329063883635154246539275987846136125714717427858776120211575390697300242405) (((9 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 320 : Nat) : Int) + (-21083199438465979281329063883635154246539275987846136125714717427858776120211575390697300242405 : Int) * 3) * (((9 * 2 ^ 320 : Nat) : Int) : Int) = (6386877908324264267903736054625021189561574291082112173715410106038800401221710074678188960567323 : Int) * 3 * ((9 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G028082P04AtanDown ^ 2)) * q11EdgeS005G028082P04AtanH2)) = N3.frac (6386877908324264267903736054625021189561574291082112173715410106038800401221710074678188960567323) (((9 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (6386877908324264267903736054625021189561574291082112173715410106038800401221710074678188960567323 : Int) * ((9 * 2 ^ 320 : Nat) : Int) = (6386877908324264267903736054625021189561574291082112173715410106038800401221710074678188960567323 : Int) * ((9 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G028082P04AtanDown ^ 2)) * q11EdgeS005G028082P04AtanH2)) = q11EdgeS005G028082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P04AtanDown ^ 2) 1 4 q11EdgeS005G028082P04AtanH2 q11EdgeS005G028082P04AtanH1 q11EdgeS005G028082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c2942a5ee6f114ee : q11EdgeS005G028082P04AtanH0 = N3.frac (23197742193960765386014550332686013938862440802554491474520060490793102956711716531964561367235573988788767114438538417709) (((9 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G028082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P04AtanH0_exact : hsum (-q11EdgeS005G028082P04AtanDown ^ 2) 0 6 = q11EdgeS005G028082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G028082P04AtanDown = N3.frac (81580137485) (1099511627776) := by simp only [q11EdgeS005G028082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (81580137485 : Int) * (81580137485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6655318832071502125225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanDown) = N3.frac (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P04AtanDown ^ 2) = (q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanDown) := pow_two q11EdgeS005G028082P04AtanDown
  have hBridge8 : (q11EdgeS005G028082P04AtanDown ^ 2) = N3.frac (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P04AtanDown ^ 2)) = N3.frac (-6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P04AtanH0 = N3.frac (23197742193960765386014550332686013938862440802554491474520060490793102956711716531964561367235573988788767114438538417709) (((9 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c2942a5ee6f114ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P04AtanH1 = N3.frac (6386877908324264267903736054625021189561574291082112173715410106038800401221710074678188960567323) (((9 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c29239a0edb20f3f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-6655318832071502125225 : Int) * (6386877908324264267903736054625021189561574291082112173715410106038800401221710074678188960567323 : Int) * (((9 * 2 ^ 400 : Nat) : Int) : Int) = (-42506708821411920888722215341092930104911332908520140955873718072725641439854219702246812285666494134361433316189022675 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P04AtanDown ^ 2)) * q11EdgeS005G028082P04AtanH1) = N3.frac (-42506708821411920888722215341092930104911332908520140955873718072725641439854219702246812285666494134361433316189022675) (((9 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 400 : Nat) : Int) + (-42506708821411920888722215341092930104911332908520140955873718072725641439854219702246812285666494134361433316189022675 : Int) * 1) * (((9 * 2 ^ 400 : Nat) : Int) : Int) = (23197742193960765386014550332686013938862440802554491474520060490793102956711716531964561367235573988788767114438538417709 : Int) * 1 * ((9 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G028082P04AtanDown ^ 2)) * q11EdgeS005G028082P04AtanH1)) = N3.frac (23197742193960765386014550332686013938862440802554491474520060490793102956711716531964561367235573988788767114438538417709) (((9 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (23197742193960765386014550332686013938862440802554491474520060490793102956711716531964561367235573988788767114438538417709 : Int) * ((9 * 2 ^ 400 : Nat) : Int) = (23197742193960765386014550332686013938862440802554491474520060490793102956711716531964561367235573988788767114438538417709 : Int) * ((9 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G028082P04AtanDown ^ 2)) * q11EdgeS005G028082P04AtanH1)) = q11EdgeS005G028082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P04AtanDown ^ 2) 0 5 q11EdgeS005G028082P04AtanH1 q11EdgeS005G028082P04AtanH0 q11EdgeS005G028082P04AtanH1_exact hBridge33
theorem q11EdgeS005G028082P04AtanP0_exact : (q11EdgeS005G028082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G028082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G028082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G028082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f92b7033a19b2f77 : q11EdgeS005G028082P04AtanP1 = N3.frac (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G028082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P04AtanP1_exact : (q11EdgeS005G028082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G028082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G028082P04AtanP1 = N3.frac (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f92b7033a19b2f77
  have hBridge2 : q11EdgeS005G028082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P04AtanDown = N3.frac (81580137485) (1099511627776) := by simp only [q11EdgeS005G028082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (81580137485 : Int) * (81580137485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6655318832071502125225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanDown) = N3.frac (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P04AtanDown ^ 2) = (q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanDown) := pow_two q11EdgeS005G028082P04AtanDown
  have hBridge10 : (q11EdgeS005G028082P04AtanDown ^ 2) = N3.frac (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6655318832071502125225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6655318832071502125225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P04AtanP0 * (q11EdgeS005G028082P04AtanDown ^ 2)) = N3.frac (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6655318832071502125225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6655318832071502125225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P04AtanP0 * (q11EdgeS005G028082P04AtanDown ^ 2)) = q11EdgeS005G028082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P04AtanDown ^ 2) 0 q11EdgeS005G028082P04AtanP0 q11EdgeS005G028082P04AtanP1 q11EdgeS005G028082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9d436beccecd9ac9 : q11EdgeS005G028082P04AtanP2 = N3.frac (44293268756525583105081042028311691581300625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G028082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P04AtanP2_exact : (q11EdgeS005G028082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G028082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G028082P04AtanP2 = N3.frac (44293268756525583105081042028311691581300625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9d436beccecd9ac9
  have hBridge2 : q11EdgeS005G028082P04AtanP1 = N3.frac (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f92b7033a19b2f77
  have hBridge3 : q11EdgeS005G028082P04AtanDown = N3.frac (81580137485) (1099511627776) := by simp only [q11EdgeS005G028082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (81580137485 : Int) * (81580137485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6655318832071502125225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanDown) = N3.frac (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P04AtanDown ^ 2) = (q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanDown) := pow_two q11EdgeS005G028082P04AtanDown
  have hBridge10 : (q11EdgeS005G028082P04AtanDown ^ 2) = N3.frac (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6655318832071502125225 : Int) * (6655318832071502125225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (44293268756525583105081042028311691581300625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P04AtanP1 * (q11EdgeS005G028082P04AtanDown ^ 2)) = N3.frac (44293268756525583105081042028311691581300625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44293268756525583105081042028311691581300625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (44293268756525583105081042028311691581300625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P04AtanP1 * (q11EdgeS005G028082P04AtanDown ^ 2)) = q11EdgeS005G028082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P04AtanDown ^ 2) 1 q11EdgeS005G028082P04AtanP1 q11EdgeS005G028082P04AtanP2 q11EdgeS005G028082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7bf024bf565153cf : q11EdgeS005G028082P04AtanP3 = N3.frac (294785825689308998978280566176301927147687739182647735557120765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G028082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P04AtanP3_exact : (q11EdgeS005G028082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G028082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G028082P04AtanP3 = N3.frac (294785825689308998978280566176301927147687739182647735557120765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7bf024bf565153cf
  have hBridge2 : q11EdgeS005G028082P04AtanP2 = N3.frac (44293268756525583105081042028311691581300625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9d436beccecd9ac9
  have hBridge3 : q11EdgeS005G028082P04AtanDown = N3.frac (81580137485) (1099511627776) := by simp only [q11EdgeS005G028082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (81580137485 : Int) * (81580137485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6655318832071502125225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanDown) = N3.frac (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P04AtanDown ^ 2) = (q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanDown) := pow_two q11EdgeS005G028082P04AtanDown
  have hBridge10 : (q11EdgeS005G028082P04AtanDown ^ 2) = N3.frac (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44293268756525583105081042028311691581300625 : Int) * (6655318832071502125225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (294785825689308998978280566176301927147687739182647735557120765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P04AtanP2 * (q11EdgeS005G028082P04AtanDown ^ 2)) = N3.frac (294785825689308998978280566176301927147687739182647735557120765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (294785825689308998978280566176301927147687739182647735557120765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (294785825689308998978280566176301927147687739182647735557120765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P04AtanP2 * (q11EdgeS005G028082P04AtanDown ^ 2)) = q11EdgeS005G028082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P04AtanDown ^ 2) 2 q11EdgeS005G028082P04AtanP2 q11EdgeS005G028082P04AtanP3 q11EdgeS005G028082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f15d8938f80c9dc1 : q11EdgeS005G028082P04AtanP4 = N3.frac (1961893657137805374990211405041428861961820095660102557871696660697188684124166625390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G028082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P04AtanP4_exact : (q11EdgeS005G028082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G028082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G028082P04AtanP4 = N3.frac (1961893657137805374990211405041428861961820095660102557871696660697188684124166625390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f15d8938f80c9dc1
  have hBridge2 : q11EdgeS005G028082P04AtanP3 = N3.frac (294785825689308998978280566176301927147687739182647735557120765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7bf024bf565153cf
  have hBridge3 : q11EdgeS005G028082P04AtanDown = N3.frac (81580137485) (1099511627776) := by simp only [q11EdgeS005G028082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (81580137485 : Int) * (81580137485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6655318832071502125225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanDown) = N3.frac (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P04AtanDown ^ 2) = (q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanDown) := pow_two q11EdgeS005G028082P04AtanDown
  have hBridge10 : (q11EdgeS005G028082P04AtanDown ^ 2) = N3.frac (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (294785825689308998978280566176301927147687739182647735557120765625 : Int) * (6655318832071502125225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1961893657137805374990211405041428861961820095660102557871696660697188684124166625390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P04AtanP3 * (q11EdgeS005G028082P04AtanDown ^ 2)) = N3.frac (1961893657137805374990211405041428861961820095660102557871696660697188684124166625390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1961893657137805374990211405041428861961820095660102557871696660697188684124166625390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1961893657137805374990211405041428861961820095660102557871696660697188684124166625390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P04AtanP3 * (q11EdgeS005G028082P04AtanDown ^ 2)) = q11EdgeS005G028082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P04AtanDown ^ 2) 3 q11EdgeS005G028082P04AtanP3 q11EdgeS005G028082P04AtanP4 q11EdgeS005G028082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f72ee0343fcb1990 : q11EdgeS005G028082P04AtanP5 = N3.frac (13057027802870866897273976354637629424235325190443645324103682757858798963025250289365815050247446133291015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G028082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P04AtanP5_exact : (q11EdgeS005G028082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G028082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G028082P04AtanP5 = N3.frac (13057027802870866897273976354637629424235325190443645324103682757858798963025250289365815050247446133291015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f72ee0343fcb1990
  have hBridge2 : q11EdgeS005G028082P04AtanP4 = N3.frac (1961893657137805374990211405041428861961820095660102557871696660697188684124166625390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f15d8938f80c9dc1
  have hBridge3 : q11EdgeS005G028082P04AtanDown = N3.frac (81580137485) (1099511627776) := by simp only [q11EdgeS005G028082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (81580137485 : Int) * (81580137485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6655318832071502125225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanDown) = N3.frac (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P04AtanDown ^ 2) = (q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanDown) := pow_two q11EdgeS005G028082P04AtanDown
  have hBridge10 : (q11EdgeS005G028082P04AtanDown ^ 2) = N3.frac (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1961893657137805374990211405041428861961820095660102557871696660697188684124166625390625 : Int) * (6655318832071502125225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (13057027802870866897273976354637629424235325190443645324103682757858798963025250289365815050247446133291015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P04AtanP4 * (q11EdgeS005G028082P04AtanDown ^ 2)) = N3.frac (13057027802870866897273976354637629424235325190443645324103682757858798963025250289365815050247446133291015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13057027802870866897273976354637629424235325190443645324103682757858798963025250289365815050247446133291015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (13057027802870866897273976354637629424235325190443645324103682757858798963025250289365815050247446133291015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P04AtanP4 * (q11EdgeS005G028082P04AtanDown ^ 2)) = q11EdgeS005G028082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P04AtanDown ^ 2) 4 q11EdgeS005G028082P04AtanP4 q11EdgeS005G028082P04AtanP5 q11EdgeS005G028082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_005f82f80a13f5db : q11EdgeS005G028082P04AtanP6 = N3.frac (86898683027327669362620083635935716711393665728192398031871681880200907970960113138652089831968056504354260986127766240586181640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G028082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P04AtanP6_exact : (q11EdgeS005G028082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G028082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G028082P04AtanP6 = N3.frac (86898683027327669362620083635935716711393665728192398031871681880200907970960113138652089831968056504354260986127766240586181640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_005f82f80a13f5db
  have hBridge2 : q11EdgeS005G028082P04AtanP5 = N3.frac (13057027802870866897273976354637629424235325190443645324103682757858798963025250289365815050247446133291015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f72ee0343fcb1990
  have hBridge3 : q11EdgeS005G028082P04AtanDown = N3.frac (81580137485) (1099511627776) := by simp only [q11EdgeS005G028082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (81580137485 : Int) * (81580137485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6655318832071502125225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanDown) = N3.frac (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P04AtanDown ^ 2) = (q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanDown) := pow_two q11EdgeS005G028082P04AtanDown
  have hBridge10 : (q11EdgeS005G028082P04AtanDown ^ 2) = N3.frac (6655318832071502125225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13057027802870866897273976354637629424235325190443645324103682757858798963025250289365815050247446133291015625 : Int) * (6655318832071502125225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (86898683027327669362620083635935716711393665728192398031871681880200907970960113138652089831968056504354260986127766240586181640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P04AtanP5 * (q11EdgeS005G028082P04AtanDown ^ 2)) = N3.frac (86898683027327669362620083635935716711393665728192398031871681880200907970960113138652089831968056504354260986127766240586181640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86898683027327669362620083635935716711393665728192398031871681880200907970960113138652089831968056504354260986127766240586181640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (86898683027327669362620083635935716711393665728192398031871681880200907970960113138652089831968056504354260986127766240586181640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P04AtanP5 * (q11EdgeS005G028082P04AtanDown ^ 2)) = q11EdgeS005G028082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P04AtanDown ^ 2) 5 q11EdgeS005G028082P04AtanP5 q11EdgeS005G028082P04AtanP6 q11EdgeS005G028082P04AtanP5_exact hBridge19
def q11EdgeS005G028082P04AtanSeries : QI := ⟨((29742204537278790937426924262332498003296325780010289397095738427914331757371929924425931024962840992083879588828310909032308363465602558770616477815770643995 : Rat) / (117 * 2 ^ 520)), ((29742204537644163123531050780295162328219497390803082254919229205797348616482052387388534072168428249204717490896770222417536028091628265246227407863110500837 : Rat) / (117 * 2 ^ 520))⟩
def q11EdgeS005G028082P04AtanShifted : QI := ⟨((137408371703391503471392858136995381593997264588083595190663906024365545343072971205259957370474162072017351532623528645207062698231150118520821028920577640079115223745694167 : Rat) / (55789947509765625 * 2 ^ 520)), ((137408371703565726506492706493757459399158556095584746447718117041469408213079388754071372720164766346848173352428270697691288686067237982762794222253880748535266986066703913 : Rat) / (55789947509765625 * 2 ^ 520))⟩
def q11EdgeS005G028082P04AtanPositive : QI := ⟨((163388679964752415441208184777221741340184727202232481576798536551681463919189463877209224003210394062069707504686704554389610216007204814732059959286573071509991711753374167 : Rat) / (55789947509765625 * 2 ^ 520)), ((163388679964926638477265499886793440642324876696055705585876115367252923240119744151188758488349365644203885826496773572840470558950603999744229200159547657434242068394276393 : Rat) / (55789947509765625 * 2 ^ 520))⟩
def q11EdgeS005G028082P04AtanValue : QI := ⟨((-938140948191 : Rat) / 1099511627776), ((-938140948189 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_63ca4ea75be848f2 : q11EdgeS005G028082P04AtanSeries.lo = N3.frac (29742204537278790937426924262332498003296325780010289397095738427914331757371929924425931024962840992083879588828310909032308363465602558770616477815770643995) (((117 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1e80e5c795dc46de : q11EdgeS005G028082P04AtanSeries.hi = N3.frac (29742204537644163123531050780295162328219497390803082254919229205797348616482052387388534072168428249204717490896770222417536028091628265246227407863110500837) (((117 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P04AtanSeries_exact : atser q11EdgeS005G028082P04AtanRatio = q11EdgeS005G028082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G028082P04AtanRatio q11EdgeS005G028082P04AtanDown q11EdgeS005G028082P04AtanUp q11EdgeS005G028082P04AtanH0 q11EdgeS005G028082P04AtanP6 q11EdgeS005G028082P04AtanSeries
    q11EdgeS005G028082P04AtanDown_exact q11EdgeS005G028082P04AtanUp_exact q11EdgeS005G028082P04AtanH0_exact q11EdgeS005G028082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P04AtanDown = N3.frac (81580137485) (1099511627776) := by simp only [q11EdgeS005G028082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082P04AtanUp = N3.frac (40790068743) (549755813888) := by simp only [q11EdgeS005G028082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G028082P04AtanH0 = N3.frac (23197742193960765386014550332686013938862440802554491474520060490793102956711716531964561367235573988788767114438538417709) (((9 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c2942a5ee6f114ee
  have hBridge7 : q11EdgeS005G028082P04AtanP6 = N3.frac (86898683027327669362620083635935716711393665728192398031871681880200907970960113138652089831968056504354260986127766240586181640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_005f82f80a13f5db
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (81580137485 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G028082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt14 : (((9 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt15 : (81580137485 : Int) * (23197742193960765386014550332686013938862440802554491474520060490793102956711716531964561367235573988788767114438538417709 : Int) * (((9 * 2 ^ 440 : Nat) : Int) : Int) = (1892474997524904776886896112350977506469024305175069153695606909229417915898301838188016313486797700388277469819542692699154578721865 : Int) * 1099511627776 * ((9 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanH0) = N3.frac (1892474997524904776886896112350977506469024305175069153695606909229417915898301838188016313486797700388277469819542692699154578721865) (((9 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (81580137485 : Int) * (86898683027327669362620083635935716711393665728192398031871681880200907970960113138652089831968056504354260986127766240586181640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (7089206508634827278747168742841834455937507316064068471971935219664973371692758417302392356074524597753469112393874847682962285233370361328125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanP6) = N3.frac (7089206508634827278747168742841834455937507316064068471971935219664973371692758417302392356074524597753469112393874847682962285233370361328125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7089206508634827278747168742841834455937507316064068471971935219664973371692758417302392356074524597753469112393874847682962285233370361328125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (7089206508634827278747168742841834455937507316064068471971935219664973371692758417302392356074524597753469112393874847682962285233370361328125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanP6) / (13 : Rat)) = N3.frac (7089206508634827278747168742841834455937507316064068471971935219664973371692758417302392356074524597753469112393874847682962285233370361328125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((9 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt32 : ((1892474997524904776886896112350977506469024305175069153695606909229417915898301838188016313486797700388277469819542692699154578721865 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (7089206508634827278747168742841834455937507316064068471971935219664973371692758417302392356074524597753469112393874847682962285233370361328125 : Int) * ((9 * 2 ^ 440 : Nat) : Int)) * (((117 * 2 ^ 520 : Nat) : Int) : Int) = (29742204537278790937426924262332498003296325780010289397095738427914331757371929924425931024962840992083879588828310909032308363465602558770616477815770643995 : Int) * ((9 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanH0) - ((q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanP6) / (13 : Rat))) = N3.frac (29742204537278790937426924262332498003296325780010289397095738427914331757371929924425931024962840992083879588828310909032308363465602558770616477815770643995) (((117 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((9 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt37 : ((1892474997524904776886896112350977506469024305175069153695606909229417915898301838188016313486797700388277469819542692699154578721865 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (7089206508634827278747168742841834455937507316064068471971935219664973371692758417302392356074524597753469112393874847682962285233370361328125 : Int) * ((9 * 2 ^ 440 : Nat) : Int)) * (((117 * 2 ^ 520 : Nat) : Int) : Int) = (29742204537278918543144079689223515452333696933030496272227427581146827252205883893946621494614352435146288930271070471476331453212860852091750678482274550245 : Int) * ((9 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanH0) + ((q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanP6) / (13 : Rat))) = N3.frac (29742204537278918543144079689223515452333696933030496272227427581146827252205883893946621494614352435146288930271070471476331453212860852091750678482274550245) (((117 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((40790068743 : Int) * 1099511627776 - (81580137485 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G028082P04AtanUp - q11EdgeS005G028082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt47 : ((29742204537278918543144079689223515452333696933030496272227427581146827252205883893946621494614352435146288930271070471476331453212860852091750678482274550245 : Int) * 1099511627776 + (1 : Int) * ((117 * 2 ^ 520 : Nat) : Int)) * (((117 * 2 ^ 520 : Nat) : Int) : Int) = (29742204537644163123531050780295162328219497390803082254919229205797348616482052387388534072168428249204717490896770222417536028091628265246227407863110500837 : Int) * ((117 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanH0) + ((q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G028082P04AtanUp - q11EdgeS005G028082P04AtanDown)) = N3.frac (29742204537644163123531050780295162328219497390803082254919229205797348616482052387388534072168428249204717490896770222417536028091628265246227407863110500837) (((117 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G028082P04AtanSeries.lo = N3.frac (29742204537278790937426924262332498003296325780010289397095738427914331757371929924425931024962840992083879588828310909032308363465602558770616477815770643995) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63ca4ea75be848f2
  have hBridge52 : q11EdgeS005G028082P04AtanSeries.hi = N3.frac (29742204537644163123531050780295162328219497390803082254919229205797348616482052387388534072168428249204717490896770222417536028091628265246227407863110500837) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e80e5c795dc46de
  have hInt53 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt54 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt55 : (29742204537278790937426924262332498003296325780010289397095738427914331757371929924425931024962840992083879588828310909032308363465602558770616477815770643995 : Int) * ((117 * 2 ^ 520 : Nat) : Int) = (29742204537278790937426924262332498003296325780010289397095738427914331757371929924425931024962840992083879588828310909032308363465602558770616477815770643995 : Int) * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanH0) - ((q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanP6) / (13 : Rat))) = q11EdgeS005G028082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt58 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt59 : (29742204537644163123531050780295162328219497390803082254919229205797348616482052387388534072168428249204717490896770222417536028091628265246227407863110500837 : Int) * ((117 * 2 ^ 520 : Nat) : Int) = (29742204537644163123531050780295162328219497390803082254919229205797348616482052387388534072168428249204717490896770222417536028091628265246227407863110500837 : Int) * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanH0) + ((q11EdgeS005G028082P04AtanDown * q11EdgeS005G028082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G028082P04AtanUp - q11EdgeS005G028082P04AtanDown)) = q11EdgeS005G028082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_66bacfd4f2b185ec : q11EdgeS005G028082P04AtanShifted.lo = N3.frac (137408371703391503471392858136995381593997264588083595190663906024365545343072971205259957370474162072017351532623528645207062698231150118520821028920577640079115223745694167) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d0983851df45b169 : q11EdgeS005G028082P04AtanShifted.hi = N3.frac (137408371703565726506492706493757459399158556095584746447718117041469408213079388754071372720164766346848173352428270697691288686067237982762794222253880748535266986066703913) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P04AtanShifted_exact : atanS q11EdgeS005G028082P04AtanReduced = q11EdgeS005G028082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G028082P04AtanReduced q11EdgeS005G028082P04AtanRatio q11EdgeS005G028082P04AtanIndex q11EdgeS005G028082P04AtanSeries q11EdgeS005G028082P04AtanShifted
    q11EdgeS005G028082P04AtanIndex_exact q11EdgeS005G028082P04AtanRatio_exact q11EdgeS005G028082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G028082P04AtanSeries.lo = N3.frac (29742204537278790937426924262332498003296325780010289397095738427914331757371929924425931024962840992083879588828310909032308363465602558770616477815770643995) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63ca4ea75be848f2
  have hBridge9 : q11EdgeS005G028082P04AtanSeries.hi = N3.frac (29742204537644163123531050780295162328219497390803082254919229205797348616482052387388534072168428249204717490896770222417536028091628265246227407863110500837) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e80e5c795dc46de
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt12 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt13 : ((643501108793284386802 : Int) * ((117 * 2 ^ 520 : Nat) : Int) + (29742204537278790937426924262332498003296325780010289397095738427914331757371929924425931024962840992083879588828310909032308363465602558770616477815770643995 : Int) * 1000000000000000000000) * (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) = (137408371703391503471392858136995381593997264588083595190663906024365545343072971205259957370474162072017351532623528645207062698231150118520821028920577640079115223745694167 : Int) * 1000000000000000000000 * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G028082P04AtanSeries.lo) = N3.frac (137408371703391503471392858136995381593997264588083595190663906024365545343072971205259957370474162072017351532623528645207062698231150118520821028920577640079115223745694167) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt17 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt18 : ((643501108793284386803 : Int) * ((117 * 2 ^ 520 : Nat) : Int) + (29742204537644163123531050780295162328219497390803082254919229205797348616482052387388534072168428249204717490896770222417536028091628265246227407863110500837 : Int) * 1000000000000000000000) * (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) = (137408371703565726506492706493757459399158556095584746447718117041469408213079388754071372720164766346848173352428270697691288686067237982762794222253880748535266986066703913 : Int) * 1000000000000000000000 * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G028082P04AtanSeries.hi) = N3.frac (137408371703565726506492706493757459399158556095584746447718117041469408213079388754071372720164766346848173352428270697691288686067237982762794222253880748535266986066703913) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G028082P04AtanShifted.lo = N3.frac (137408371703391503471392858136995381593997264588083595190663906024365545343072971205259957370474162072017351532623528645207062698231150118520821028920577640079115223745694167) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66bacfd4f2b185ec
  have hBridge21 : q11EdgeS005G028082P04AtanShifted.hi = N3.frac (137408371703565726506492706493757459399158556095584746447718117041469408213079388754071372720164766346848173352428270697691288686067237982762794222253880748535266986066703913) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0983851df45b169
  have hInt22 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt23 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt24 : (137408371703391503471392858136995381593997264588083595190663906024365545343072971205259957370474162072017351532623528645207062698231150118520821028920577640079115223745694167 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) = (137408371703391503471392858136995381593997264588083595190663906024365545343072971205259957370474162072017351532623528645207062698231150118520821028920577640079115223745694167 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G028082P04AtanSeries.lo) = q11EdgeS005G028082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt27 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt28 : (137408371703565726506492706493757459399158556095584746447718117041469408213079388754071372720164766346848173352428270697691288686067237982762794222253880748535266986066703913 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) = (137408371703565726506492706493757459399158556095584746447718117041469408213079388754071372720164766346848173352428270697691288686067237982762794222253880748535266986066703913 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G028082P04AtanSeries.hi) = q11EdgeS005G028082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G028082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_53353da7082ba951 : q11EdgeS005G028082P04AtanPositive.lo = N3.frac (163388679964752415441208184777221741340184727202232481576798536551681463919189463877209224003210394062069707504686704554389610216007204814732059959286573071509991711753374167) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0e096b7e51ee51d0 : q11EdgeS005G028082P04AtanPositive.hi = N3.frac (163388679964926638477265499886793440642324876696055705585876115367252923240119744151188758488349365644203885826496773572840470558950603999744229200159547657434242068394276393) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P04AtanPositive_exact : atanP q11EdgeS005G028082P04AtanMagnitude = q11EdgeS005G028082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G028082P04AtanMagnitude q11EdgeS005G028082P04AtanReduced q11EdgeS005G028082P04AtanShifted q11EdgeS005G028082P04AtanPositive
    q11EdgeS005G028082P04AtanReduced_exact q11EdgeS005G028082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P04AtanMagnitude = N3.frac (11309900765242541278661) (9870872568725000000000) := by simp only [q11EdgeS005G028082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 9870872568725000000000 < (11309900765242541278661 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G028082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G028082P04AtanShifted.lo = N3.frac (137408371703391503471392858136995381593997264588083595190663906024365545343072971205259957370474162072017351532623528645207062698231150118520821028920577640079115223745694167) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66bacfd4f2b185ec
  have hBridge24 : q11EdgeS005G028082P04AtanShifted.hi = N3.frac (137408371703565726506492706493757459399158556095584746447718117041469408213079388754071372720164766346848173352428270697691288686067237982762794222253880748535266986066703913) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0983851df45b169
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt32 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt33 : ((157079632679489661923 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) - (137408371703565726506492706493757459399158556095584746447718117041469408213079388754071372720164766346848173352428270697691288686067237982762794222253880748535266986066703913 : Int) * 100000000000000000000) * (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) = (163388679964752415441208184777221741340184727202232481576798536551681463919189463877209224003210394062069707504686704554389610216007204814732059959286573071509991711753374167 : Int) * 100000000000000000000 * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G028082P04AtanShifted.hi) = N3.frac (163388679964752415441208184777221741340184727202232481576798536551681463919189463877209224003210394062069707504686704554389610216007204814732059959286573071509991711753374167) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt42 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt43 : ((314159265358979323847 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) - (137408371703391503471392858136995381593997264588083595190663906024365545343072971205259957370474162072017351532623528645207062698231150118520821028920577640079115223745694167 : Int) * 200000000000000000000) * (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) = (163388679964926638477265499886793440642324876696055705585876115367252923240119744151188758488349365644203885826496773572840470558950603999744229200159547657434242068394276393 : Int) * 200000000000000000000 * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G028082P04AtanShifted.lo) = N3.frac (163388679964926638477265499886793440642324876696055705585876115367252923240119744151188758488349365644203885826496773572840470558950603999744229200159547657434242068394276393) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G028082P04AtanPositive.lo = N3.frac (163388679964752415441208184777221741340184727202232481576798536551681463919189463877209224003210394062069707504686704554389610216007204814732059959286573071509991711753374167) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53353da7082ba951
  have hBridge46 : q11EdgeS005G028082P04AtanPositive.hi = N3.frac (163388679964926638477265499886793440642324876696055705585876115367252923240119744151188758488349365644203885826496773572840470558950603999744229200159547657434242068394276393) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e096b7e51ee51d0
  have hInt47 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt48 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt49 : (163388679964752415441208184777221741340184727202232481576798536551681463919189463877209224003210394062069707504686704554389610216007204814732059959286573071509991711753374167 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) = (163388679964752415441208184777221741340184727202232481576798536551681463919189463877209224003210394062069707504686704554389610216007204814732059959286573071509991711753374167 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G028082P04AtanShifted.hi) = q11EdgeS005G028082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt52 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt53 : (163388679964926638477265499886793440642324876696055705585876115367252923240119744151188758488349365644203885826496773572840470558950603999744229200159547657434242068394276393 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) = (163388679964926638477265499886793440642324876696055705585876115367252923240119744151188758488349365644203885826496773572840470558950603999744229200159547657434242068394276393 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G028082P04AtanShifted.lo) = q11EdgeS005G028082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G028082P04AtanValue_exact : atanI q11EdgeS005G028082P04AtanArgument = q11EdgeS005G028082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G028082P04AtanArgument q11EdgeS005G028082P04AtanMagnitude q11EdgeS005G028082P04AtanPositive q11EdgeS005G028082P04AtanValue
    q11EdgeS005G028082P04AtanMagnitude_exact q11EdgeS005G028082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P04AtanArgument = N3.frac (-11309900765242541278661) (9870872568725000000000) := by simp only [q11EdgeS005G028082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-11309900765242541278661 : Int) * 1 < (0 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G028082P04AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082P04AtanPositive.lo = N3.frac (163388679964752415441208184777221741340184727202232481576798536551681463919189463877209224003210394062069707504686704554389610216007204814732059959286573071509991711753374167) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53353da7082ba951
  have hBridge10 : q11EdgeS005G028082P04AtanPositive.hi = N3.frac (163388679964926638477265499886793440642324876696055705585876115367252923240119744151188758488349365644203885826496773572840470558950603999744229200159547657434242068394276393) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e096b7e51ee51d0
  have hBridge11 : (-q11EdgeS005G028082P04AtanPositive.hi) = N3.frac (-163388679964926638477265499886793440642324876696055705585876115367252923240119744151188758488349365644203885826496773572840470558950603999744229200159547657434242068394276393) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (163388679964926638477265499886793440642324876696055705585876115367252923240119744151188758488349365644203885826496773572840470558950603999744229200159547657434242068394276393) (((55789947509765625 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((55789947509765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt13 : (-938140948191 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) ≤ (-163388679964926638477265499886793440642324876696055705585876115367252923240119744151188758488349365644203885826496773572840470558950603999744229200159547657434242068394276393 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 26818036150470883849848413415155871606728604192931624980275445478053118453062322678938406148282789157846582110129402123999341974827710297780828340729611698992040570920108032 rfl
  have hInt14 : (-163388679964926638477265499886793440642324876696055705585876115367252923240119744151188758488349365644203885826496773572840470558950603999744229200159547657434242068394276393 : Int) * 1099511627776 < ((-938140948191 : Int)+1) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 164675314411453415545923183849258678797944955500587665204497099555570708636611138781732894252782604035480288911332862030039867533106585195838890523248884301007959429079891967 rfl
  have hBridge15 : (rdn (-q11EdgeS005G028082P04AtanPositive.hi)) = N3.frac (-938140948191) 1099511627776 := root129_rdn_cert (-938140948191 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G028082P04AtanPositive.lo) = N3.frac (-163388679964752415441208184777221741340184727202232481576798536551681463919189463877209224003210394062069707504686704554389610216007204814732059959286573071509991711753374167) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (163388679964752415441208184777221741340184727202232481576798536551681463919189463877209224003210394062069707504686704554389610216007204814732059959286573071509991711753374167) (((55789947509765625 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((55789947509765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt18 : ((-938140948189 : Int)-1) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) < (-163388679964752415441208184777221741340184727202232481576798536551681463919189463877209224003210394062069707504686704554389610216007204814732059959286573071509991711753374167 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26884939560001861811415714029260331639610532312585618569412234048249342014530080284143831594173882622160660272479171507302565414175399205203627693403202761778978581441937407 rfl
  have hInt19 : (-163388679964752415441208184777221741340184727202232481576798536551681463919189463877209224003210394062069707504686704554389610216007204814732059959286573071509991711753374167 : Int) * 1099511627776 ≤ (-938140948189 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 164608411001922437584355883235154218765063027380933671615360310985374485075143381176527468806891510571166210748983092646736644093758896288416091170575293238221021418558062592 rfl
  have hBridge20 : (rup (-q11EdgeS005G028082P04AtanPositive.lo)) = N3.frac (-938140948189) 1099511627776 := root129_rup_cert (-938140948189 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G028082P04AtanValue.lo = N3.frac (-938140948191) (1099511627776) := by simp only [q11EdgeS005G028082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G028082P04AtanValue.hi = N3.frac (-938140948189) (1099511627776) := by simp only [q11EdgeS005G028082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-938140948191 : Int) * 1099511627776 = (-938140948191 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G028082P04AtanPositive.hi)) = q11EdgeS005G028082P04AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-938140948189 : Int) * 1099511627776 = (-938140948189 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G028082P04AtanPositive.lo)) = q11EdgeS005G028082P04AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G028082P04 : EV := ⟨⟨((31465167063 : Rat) / 137438953472), ((251721336507 : Rat) / 1099511627776)⟩, ⟨((-155808946459 : Rat) / 2199023255552), ((-155808946457 : Rat) / 2199023255552)⟩, ⟨((-938140948191 : Rat) / 1099511627776), ((-938140948189 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G028082P04AtU_exact : edge q11EdgeS005G028082P04U q11EdgeS005G028082Y = q11EdgeS005G028082P04 := by
  refine q11Edge082_exact q11EdgeS005G028082P04U q11EdgeS005G028082Y q11EdgeS005G028082P04LogArgument q11EdgeS005G028082P04AtanArgument q11EdgeS005G028082P04LogValue q11EdgeS005G028082P04AtanValue q11EdgeS005G028082P04
    q11EdgeS005G028082P04LogArgument_exact q11EdgeS005G028082P04AtanArgument_exact q11EdgeS005G028082P04LogValue_exact q11EdgeS005G028082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P04U = N3.frac (-11309900765242541278661) (16113808892737770805000) := by simp only [q11EdgeS005G028082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-11309900765242541278661 : Int) * 1 < (0 : Int) * 16113808892737770805000 := by decide +kernel
  have hBridge19 : q11EdgeS005G028082P04U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (3222761778547554161 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 3222761778547554161 ≤ (1974174513745000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G028082P04LogValue.lo = N3.frac (-155808946459) (1099511627776) := by simp only [q11EdgeS005G028082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G028082P04LogValue.hi = N3.frac (-155808946457) (1099511627776) := by simp only [q11EdgeS005G028082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-155808946459 : Int) * (2199023255552 : Int) = (-155808946459 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P04LogValue.lo) = N3.frac (-155808946459) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-155808946457 : Int) * (2199023255552 : Int) = (-155808946457 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P04LogValue.hi) = N3.frac (-155808946457) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G028082P04AtanValue.lo = N3.frac (-938140948191) (1099511627776) := by simp only [q11EdgeS005G028082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G028082P04AtanValue.hi = N3.frac (-938140948189) (1099511627776) := by simp only [q11EdgeS005G028082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-155808946457 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2354832202009 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P04LogValue.hi) - (1 : Rat)) = N3.frac (-2354832202009) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (35434640490650981125846319759360000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-11309900765242541278661 : Int) * (-2354832202009 : Int) * (35434640490650981125846319759360000 : Int) = (26632918523519367650192361113029949 : Int) * 16113808892737770805000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P04LogValue.hi) - (1 : Rat))) = N3.frac (26632918523519367650192361113029949) (35434640490650981125846319759360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1974174513745000000 : Int) * (-938140948191 : Int) * (55366625766642158009134874624 : Int) = (-28938342972175635349770234375 : Int) * 3222761778547554161 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G028082Y * q11EdgeS005G028082P04AtanValue.lo) = N3.frac (-28938342972175635349770234375) (55366625766642158009134874624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (35434640490650981125846319759360000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (35434640490650981125846319759360000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((26632918523519367650192361113029949 : Int) * 55366625766642158009134874624 + (-28938342972175635349770234375 : Int) * 35434640490650981125846319759360000) * (35434640490650981125846319759360000 : Int) = (8112379021326961026339411113029949 : Int) * 35434640490650981125846319759360000 * 55366625766642158009134874624 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P04AtanValue.lo)) = N3.frac (8112379021326961026339411113029949) (35434640490650981125846319759360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-155808946459 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2354832202011 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P04LogValue.lo) - (1 : Rat)) = N3.frac (-2354832202011) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (35434640490650981125846319759360000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-11309900765242541278661 : Int) * (-2354832202011 : Int) * (35434640490650981125846319759360000 : Int) = (26632918523541987451722846195587271 : Int) * 16113808892737770805000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P04LogValue.lo) - (1 : Rat))) = N3.frac (26632918523541987451722846195587271) (35434640490650981125846319759360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1974174513745000000 : Int) * (-938140948189 : Int) * (55366625766642158009134874624 : Int) = (-28938342972113942396215703125 : Int) * 3222761778547554161 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G028082Y * q11EdgeS005G028082P04AtanValue.hi) = N3.frac (-28938342972113942396215703125) (55366625766642158009134874624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (35434640490650981125846319759360000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (35434640490650981125846319759360000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((26632918523541987451722846195587271 : Int) * 55366625766642158009134874624 + (-28938342972113942396215703125 : Int) * 35434640490650981125846319759360000) * (35434640490650981125846319759360000 : Int) = (8112379021389064318144796195587271 : Int) * 35434640490650981125846319759360000 * 55366625766642158009134874624 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P04AtanValue.hi)) = N3.frac (8112379021389064318144796195587271) (35434640490650981125846319759360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (35434640490650981125846319759360000 : Nat) := by decide +kernel
  have hInt79 : (251721336504 : Int) * 35434640490650981125846319759360000 ≤ (8112379021326961026339411113029949 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (8112379021326961026339411113029949 : Int) * 1099511627776 < ((251721336504 : Int)+1) * 35434640490650981125846319759360000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P04AtanValue.lo))) = N3.frac (251721336504) 1099511627776 := root129_rdn_cert (251721336504 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (35434640490650981125846319759360000 : Nat) := by decide +kernel
  have hInt83 : ((251721336507 : Int)-1) * 35434640490650981125846319759360000 < (8112379021389064318144796195587271 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (8112379021389064318144796195587271 : Int) * 1099511627776 ≤ (251721336507 : Int) * 35434640490650981125846319759360000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P04AtanValue.hi))) = N3.frac (251721336507) 1099511627776 := root129_rup_cert (251721336507 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G028082P04.g.lo = N3.frac (31465167063) (137438953472) := by simp only [q11EdgeS005G028082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (251721336504 : Int) * 137438953472 = (31465167063 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P04AtanValue.lo))) = q11EdgeS005G028082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G028082P04.g.hi = N3.frac (251721336507) (1099511627776) := by simp only [q11EdgeS005G028082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (251721336507 : Int) * 1099511627776 = (251721336507 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P04AtanValue.hi))) = q11EdgeS005G028082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G028082P04.l.lo = N3.frac (-155808946459) (2199023255552) := by simp only [q11EdgeS005G028082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-155808946459 : Int) * 2199023255552 = (-155808946459 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P04LogValue.lo) = q11EdgeS005G028082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G028082P04.l.hi = N3.frac (-155808946457) (2199023255552) := by simp only [q11EdgeS005G028082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-155808946457 : Int) * 2199023255552 = (-155808946457 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P04LogValue.hi) = q11EdgeS005G028082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G028082P04.a.lo = N3.frac (-938140948191) (1099511627776) := by simp only [q11EdgeS005G028082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-938140948191 : Int) * 1099511627776 = (-938140948191 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G028082P04AtanValue.lo = q11EdgeS005G028082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G028082P04.a.hi = N3.frac (-938140948189) (1099511627776) := by simp only [q11EdgeS005G028082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-938140948189 : Int) * 1099511627776 = (-938140948189 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G028082P04AtanValue.hi = q11EdgeS005G028082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G028082P04_exact : edge (q11EdgeS005G028082X - pinnedEdge 4) q11EdgeS005G028082Y = q11EdgeS005G028082P04 := by
  rw [q11EdgeS005G028082P04U_exact]
  exact q11EdgeS005G028082P04AtU_exact

end Li2Lean.P0.Q11Data
end
