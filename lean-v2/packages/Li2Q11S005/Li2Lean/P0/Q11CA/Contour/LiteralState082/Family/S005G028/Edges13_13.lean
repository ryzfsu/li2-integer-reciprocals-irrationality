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

def q11EdgeS005G028082F04U : Rat := ((73287595921630755447589 : Rat) / 16113808892737770805000)
def q11EdgeS005G028082F04LogArgument : Rat := ((5468505841240236618825267728803601199725912921 : Rat) / 259654837031674863180278301880710348025000000)
def q11EdgeS005G028082F04AtanArgument : Rat := ((73287595921630755447589 : Rat) / 9870872568725000000000)
theorem q11EdgeS005G028082F04U_exact : q11EdgeS005G028082X + frequencyEdge 4 = q11EdgeS005G028082F04U := by
  have hBridge1 : q11EdgeS005G028082X = N3.frac (775455904310786825089) (16113808892737770805000) := by simp only [q11EdgeS005G028082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((775455904310786825089 : Int) * 2 + (9 : Int) * 16113808892737770805000) * (16113808892737770805000 : Int) = (73287595921630755447589 : Int) * 16113808892737770805000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G028082X + frequencyEdge 4) = N3.frac (73287595921630755447589) (16113808892737770805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G028082F04U = N3.frac (73287595921630755447589) (16113808892737770805000) := by simp only [q11EdgeS005G028082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (73287595921630755447589 : Int) * 16113808892737770805000 = (73287595921630755447589 : Int) * 16113808892737770805000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G028082X + frequencyEdge 4) = q11EdgeS005G028082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G028082F04LogArgument_exact : q11EdgeS005G028082F04U ^ 2 + q11EdgeS005G028082Y ^ 2 = q11EdgeS005G028082F04LogArgument := by
  have hBridge1 : q11EdgeS005G028082F04U = N3.frac (73287595921630755447589) (16113808892737770805000) := by simp only [q11EdgeS005G028082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (73287595921630755447589 : Int) * (73287595921630755447589 : Int) * (259654837031674863180278301880710348025000000 : Int) = (5371071715972228938977142103803601199725912921 : Int) * 16113808892737770805000 * 16113808892737770805000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F04U * q11EdgeS005G028082F04U) = N3.frac (5371071715972228938977142103803601199725912921) (259654837031674863180278301880710348025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F04U ^ 2) = (q11EdgeS005G028082F04U * q11EdgeS005G028082F04U) := pow_two q11EdgeS005G028082F04U
  have hBridge8 : (q11EdgeS005G028082F04U ^ 2) = N3.frac (5371071715972228938977142103803601199725912921) (259654837031674863180278301880710348025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((5371071715972228938977142103803601199725912921 : Int) * 10386193481266994527211132075228413921 + (3897365010720307193925025000000000000 : Int) * 259654837031674863180278301880710348025000000) * (259654837031674863180278301880710348025000000 : Int) = (5468505841240236618825267728803601199725912921 : Int) * 259654837031674863180278301880710348025000000 * 10386193481266994527211132075228413921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G028082F04U ^ 2) + (q11EdgeS005G028082Y ^ 2)) = N3.frac (5468505841240236618825267728803601199725912921) (259654837031674863180278301880710348025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G028082F04LogArgument = N3.frac (5468505841240236618825267728803601199725912921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5468505841240236618825267728803601199725912921 : Int) * 259654837031674863180278301880710348025000000 = (5468505841240236618825267728803601199725912921 : Int) * 259654837031674863180278301880710348025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G028082F04U ^ 2) + (q11EdgeS005G028082Y ^ 2)) = q11EdgeS005G028082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G028082F04AtanArgument_exact : q11EdgeS005G028082F04U / q11EdgeS005G028082Y = q11EdgeS005G028082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G028082F04U = N3.frac (73287595921630755447589) (16113808892737770805000) := by simp only [q11EdgeS005G028082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082Y = N3.frac (1974174513745000000) (3222761778547554161) := by simp only [q11EdgeS005G028082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1974174513745000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (73287595921630755447589 : Int) * 3222761778547554161 * (9870872568725000000000 : Int) = (73287595921630755447589 : Int) * 16113808892737770805000 * (1974174513745000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F04U / q11EdgeS005G028082Y) = N3.frac (73287595921630755447589) (9870872568725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G028082F04AtanArgument = N3.frac (73287595921630755447589) (9870872568725000000000) := by simp only [q11EdgeS005G028082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (73287595921630755447589 : Int) * 9870872568725000000000 = (73287595921630755447589 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G028082F04U / q11EdgeS005G028082Y) = q11EdgeS005G028082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G028082F04LogK : Int := 4
def q11EdgeS005G028082F04LogDown : Rat := ((1447278487987 : Rat) / 1099511627776)
def q11EdgeS005G028082F04LogUp : Rat := ((361819621997 : Rat) / 274877906944)
def q11EdgeS005G028082F04LogY : Rat := ((347766860211 : Rat) / 2546790115763)
theorem q11EdgeS005G028082F04LogK_exact : logRed q11EdgeS005G028082F04LogArgument = q11EdgeS005G028082F04LogK := by
  have hBridge1 : q11EdgeS005G028082F04LogArgument = N3.frac (5468505841240236618825267728803601199725912921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (259654837031674863180278301880710348025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (57689084584493969397307172589280833535685481 : Int) * 5468505841240236618825267728803601199725912921 + (-1214970996236913238124435859596571126352862570 : Int) * 259654837031674863180278301880710348025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G028082F04LogArgument.num = (5468505841240236618825267728803601199725912921 : Int) ∧ q11EdgeS005G028082F04LogArgument.den = (259654837031674863180278301880710348025000000 : Nat) := N3.canonical hInt2 (57689084584493969397307172589280833535685481) (-1214970996236913238124435859596571126352862570) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 151 ≤ 5468505841240236618825267728803601199725912921 := by decide +kernel
  have hInt6 : (5468505841240236618825267728803601199725912921 : Nat) < 2 ^ (151 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 5468505841240236618825267728803601199725912921 = 151 := N3.log2 hInt5 hInt6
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
  have hInt21 : (5468505841240236618825267728803601199725912921 : Int) * 1 * (4154477392506797810884452830091365568400000000 : Int) = (5468505841240236618825267728803601199725912921 : Int) * 259654837031674863180278301880710348025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082F04LogArgument / pow2z (4 : Int)) = N3.frac (5468505841240236618825267728803601199725912921) (4154477392506797810884452830091365568400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (5468505841240236618825267728803601199725912921 : Int) * 3 ≤ (4 : Int) * 4154477392506797810884452830091365568400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G028082F04LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (4154477392506797810884452830091365568400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 4154477392506797810884452830091365568400000000 ≤ (5468505841240236618825267728803601199725912921 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G028082F04LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (151 : Int) - 147 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G028082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G028082F04LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5468505841240236618825267728803601199725912921 : Int) - (Nat.log2 259654837031674863180278301880710348025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G028082F04LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G028082F04LogDown_exact : rdn (q11EdgeS005G028082F04LogArgument / pow2z q11EdgeS005G028082F04LogK) = q11EdgeS005G028082F04LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G028082F04LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G028082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G028082F04LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F04LogArgument = N3.frac (5468505841240236618825267728803601199725912921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4154477392506797810884452830091365568400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5468505841240236618825267728803601199725912921 : Int) * 1 * (4154477392506797810884452830091365568400000000 : Int) = (5468505841240236618825267728803601199725912921 : Int) * 259654837031674863180278301880710348025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F04LogArgument / pow2z q11EdgeS005G028082F04LogK) = N3.frac (5468505841240236618825267728803601199725912921) (4154477392506797810884452830091365568400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4154477392506797810884452830091365568400000000 : Nat) := by decide +kernel
  have hInt17 : (1447278487987 : Int) * 4154477392506797810884452830091365568400000000 ≤ (5468505841240236618825267728803601199725912921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (5468505841240236618825267728803601199725912921 : Int) * 1099511627776 < ((1447278487987 : Int)+1) * 4154477392506797810884452830091365568400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G028082F04LogArgument / pow2z q11EdgeS005G028082F04LogK)) = N3.frac (1447278487987) 1099511627776 := root129_rdn_cert (1447278487987 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G028082F04LogDown = N3.frac (1447278487987) (1099511627776) := by simp only [q11EdgeS005G028082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1447278487987 : Int) * 1099511627776 = (1447278487987 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G028082F04LogArgument / pow2z q11EdgeS005G028082F04LogK)) = q11EdgeS005G028082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G028082F04LogUp_exact : rup (q11EdgeS005G028082F04LogArgument / pow2z q11EdgeS005G028082F04LogK) = q11EdgeS005G028082F04LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G028082F04LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G028082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G028082F04LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F04LogArgument = N3.frac (5468505841240236618825267728803601199725912921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4154477392506797810884452830091365568400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5468505841240236618825267728803601199725912921 : Int) * 1 * (4154477392506797810884452830091365568400000000 : Int) = (5468505841240236618825267728803601199725912921 : Int) * 259654837031674863180278301880710348025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F04LogArgument / pow2z q11EdgeS005G028082F04LogK) = N3.frac (5468505841240236618825267728803601199725912921) (4154477392506797810884452830091365568400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4154477392506797810884452830091365568400000000 : Nat) := by decide +kernel
  have hInt17 : ((1447278487988 : Int)-1) * 4154477392506797810884452830091365568400000000 < (5468505841240236618825267728803601199725912921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (5468505841240236618825267728803601199725912921 : Int) * 1099511627776 ≤ (1447278487988 : Int) * 4154477392506797810884452830091365568400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G028082F04LogArgument / pow2z q11EdgeS005G028082F04LogK)) = N3.frac (1447278487988) 1099511627776 := root129_rup_cert (1447278487988 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G028082F04LogUp = N3.frac (361819621997) (274877906944) := by simp only [q11EdgeS005G028082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1447278487988 : Int) * 274877906944 = (361819621997 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G028082F04LogArgument / pow2z q11EdgeS005G028082F04LogK)) = q11EdgeS005G028082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G028082F04LogY_exact : logCoordinate q11EdgeS005G028082F04LogDown = q11EdgeS005G028082F04LogY := by
  have hBridge1 : q11EdgeS005G028082F04LogDown = N3.frac (1447278487987) (1099511627776) := by simp only [q11EdgeS005G028082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1447278487987 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (347766860211 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G028082F04LogDown - (1 : Rat)) = N3.frac (347766860211) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1447278487987 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2546790115763 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G028082F04LogDown + (1 : Rat)) = N3.frac (2546790115763) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2546790115763 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2546790115763 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (347766860211 : Int) * 1099511627776 * (2546790115763 : Int) = (347766860211 : Int) * 1099511627776 * (2546790115763 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G028082F04LogDown - (1 : Rat)) / (q11EdgeS005G028082F04LogDown + (1 : Rat))) = N3.frac (347766860211) (2546790115763) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G028082F04LogDown = ((q11EdgeS005G028082F04LogDown - (1 : Rat)) / (q11EdgeS005G028082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G028082F04LogDown = N3.frac (347766860211) (2546790115763) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G028082F04LogY = N3.frac (347766860211) (2546790115763) := by simp only [q11EdgeS005G028082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2546790115763 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2546790115763 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (347766860211 : Int) * 2546790115763 = (347766860211 : Int) * 2546790115763 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G028082F04LogDown = q11EdgeS005G028082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G028082F04LogH0 : Rat := ((4447476496330013289948436901784656241193450528365799022190272500331448008068084840896552747957813109056242085373697345542435948 : Rat) / 4419694859695624872834059018184121353535961640187700712083868375057568267748018607962394211913923510731258505664619236474961865)
def q11EdgeS005G028082F04LogH1 : Rat := ((689132437598688979697084614507074163476854690140055927345125767424164256851832985943957016818070834369 : Rat) / 2044218101411456022388027214182487419329492011250680100946327390025569821838438285857733583347014742755)
def q11EdgeS005G028082F04LogH2 : Rat := ((21295103633071504119858249859380033133448205634640372464885955954484813961568 : Rat) / 105055710324813515025183821692819651245445812497117278621997172661563526081465)
def q11EdgeS005G028082F04LogH3 : Rat := ((469583872230528381621135028365659852720768921852455 : Rat) / 3239390825537852198847076138921706164942663510071197)
def q11EdgeS005G028082F04LogH4 : Rat := ((72436014932778419286474548 : Rat) / 642127849481063379166144731)
def q11EdgeS005G028082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G028082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G028082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G028082F04LogP1 : Rat := ((120941789061017214964521 : Rat) / 6486139893748114941072169)
def q11EdgeS005G028082F04LogP2 : Rat := ((14626916341279583278936583058164565459288759441 : Rat) / 42070010721270807777234755050931248895359266364561)
def q11EdgeS005G028082F04LogP3 : Rat := ((1769005430760181049592997715770533727725983000075555312964670918792761 : Rat) / 272871974869645493571906030370960133105054058434070853563629019900165002809)
def q11EdgeS005G028082F04LogP4 : Rat := ((213946681654791710743773902482203003175188866984309794394367218630947221496980878852766632481 : Rat) / 1769885802087840712024265986305183912839387022727861559260889515173653525401245269140894877356722721)
def q11EdgeS005G028082F04LogP5 : Rat := ((25875094442998420585198903653949478878847282018185562877012449483611459905262883305172391796114478867101853061206601 : Rat) / 11479726908300324345023529917361354165028471792695326524893164610539138357787061319382842108867333794107164949778231783051849)
def q11EdgeS005G028082F04LogP6 : Rat := ((3129380214059013709604099726511653249300553594217002506244512297059577744348898352500036013403800928493533387550017422957333687877666003121 : Rat) / 74459114669260441778623903389579740381687403852882814375018980758386927434180955890390969687701274275551672228248565137720648907034861024126977890481)
theorem q11EdgeS005G028082F04LogH6_exact : hsum (q11EdgeS005G028082F04LogY ^ 2) 6 0 = q11EdgeS005G028082F04LogH6 := by
  have hBridge1 : q11EdgeS005G028082F04LogY = N3.frac (347766860211) (2546790115763) := by simp only [q11EdgeS005G028082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2546790115763 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2546790115763 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6486139893748114941072169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (347766860211 : Int) * (347766860211 : Int) * (6486139893748114941072169 : Int) = (120941789061017214964521 : Int) * 2546790115763 * 2546790115763 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogY) = N3.frac (120941789061017214964521) (6486139893748114941072169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F04LogY ^ 2) = (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogY) := pow_two q11EdgeS005G028082F04LogY
  have hBridge8 : (q11EdgeS005G028082F04LogY ^ 2) = N3.frac (120941789061017214964521) (6486139893748114941072169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G028082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G028082F04LogH5_exact : hsum (q11EdgeS005G028082F04LogY ^ 2) 5 1 = q11EdgeS005G028082F04LogH5 := by
  have hBridge1 : q11EdgeS005G028082F04LogY = N3.frac (347766860211) (2546790115763) := by simp only [q11EdgeS005G028082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2546790115763 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2546790115763 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6486139893748114941072169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (347766860211 : Int) * (347766860211 : Int) * (6486139893748114941072169 : Int) = (120941789061017214964521 : Int) * 2546790115763 * 2546790115763 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogY) = N3.frac (120941789061017214964521) (6486139893748114941072169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F04LogY ^ 2) = (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogY) := pow_two q11EdgeS005G028082F04LogY
  have hBridge8 : (q11EdgeS005G028082F04LogY ^ 2) = N3.frac (120941789061017214964521) (6486139893748114941072169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6486139893748114941072169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (120941789061017214964521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6486139893748114941072169 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082F04LogY ^ 2) * q11EdgeS005G028082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G028082F04LogY ^ 2) * q11EdgeS005G028082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G028082F04LogY ^ 2) * q11EdgeS005G028082F04LogH6)) = q11EdgeS005G028082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082F04LogY ^ 2) 5 0 q11EdgeS005G028082F04LogH6 q11EdgeS005G028082F04LogH5 q11EdgeS005G028082F04LogH6_exact hBridge32
theorem q11EdgeS005G028082F04LogH4_exact : hsum (q11EdgeS005G028082F04LogY ^ 2) 4 2 = q11EdgeS005G028082F04LogH4 := by
  have hBridge1 : q11EdgeS005G028082F04LogY = N3.frac (347766860211) (2546790115763) := by simp only [q11EdgeS005G028082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2546790115763 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2546790115763 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6486139893748114941072169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (347766860211 : Int) * (347766860211 : Int) * (6486139893748114941072169 : Int) = (120941789061017214964521 : Int) * 2546790115763 * 2546790115763 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogY) = N3.frac (120941789061017214964521) (6486139893748114941072169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F04LogY ^ 2) = (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogY) := pow_two q11EdgeS005G028082F04LogY
  have hBridge8 : (q11EdgeS005G028082F04LogY ^ 2) = N3.frac (120941789061017214964521) (6486139893748114941072169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F04LogH4 = N3.frac (72436014932778419286474548) (642127849481063379166144731) := by simp only [q11EdgeS005G028082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6486139893748114941072169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (71347538831229264351793859 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (120941789061017214964521 : Int) * (1 : Int) * (71347538831229264351793859 : Int) = (120941789061017214964521 : Int) * 6486139893748114941072169 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082F04LogY ^ 2) * q11EdgeS005G028082F04LogH5) = N3.frac (120941789061017214964521) (71347538831229264351793859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (71347538831229264351793859 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (642127849481063379166144731 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 71347538831229264351793859 + (120941789061017214964521 : Int) * 9) * (642127849481063379166144731 : Int) = (72436014932778419286474548 : Int) * 9 * 71347538831229264351793859 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G028082F04LogY ^ 2) * q11EdgeS005G028082F04LogH5)) = N3.frac (72436014932778419286474548) (642127849481063379166144731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (642127849481063379166144731 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (642127849481063379166144731 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (72436014932778419286474548 : Int) * 642127849481063379166144731 = (72436014932778419286474548 : Int) * 642127849481063379166144731 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G028082F04LogY ^ 2) * q11EdgeS005G028082F04LogH5)) = q11EdgeS005G028082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082F04LogY ^ 2) 4 1 q11EdgeS005G028082F04LogH5 q11EdgeS005G028082F04LogH4 q11EdgeS005G028082F04LogH5_exact hBridge32
theorem q11EdgeS005G028082F04LogH3_exact : hsum (q11EdgeS005G028082F04LogY ^ 2) 3 3 = q11EdgeS005G028082F04LogH3 := by
  have hBridge1 : q11EdgeS005G028082F04LogY = N3.frac (347766860211) (2546790115763) := by simp only [q11EdgeS005G028082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2546790115763 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2546790115763 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6486139893748114941072169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (347766860211 : Int) * (347766860211 : Int) * (6486139893748114941072169 : Int) = (120941789061017214964521 : Int) * 2546790115763 * 2546790115763 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogY) = N3.frac (120941789061017214964521) (6486139893748114941072169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F04LogY ^ 2) = (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogY) := pow_two q11EdgeS005G028082F04LogY
  have hBridge8 : (q11EdgeS005G028082F04LogY ^ 2) = N3.frac (120941789061017214964521) (6486139893748114941072169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F04LogH3 = N3.frac (469583872230528381621135028365659852720768921852455) (3239390825537852198847076138921706164942663510071197) := by simp only [q11EdgeS005G028082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082F04LogH4 = N3.frac (72436014932778419286474548) (642127849481063379166144731) := by simp only [q11EdgeS005G028082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6486139893748114941072169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (642127849481063379166144731 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (462770117933978885549582305560243737848951930010171 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (120941789061017214964521 : Int) * (72436014932778419286474548 : Int) * (462770117933978885549582305560243737848951930010171 : Int) = (973393470935642295936103257916587838830998834612 : Int) * 6486139893748114941072169 * 642127849481063379166144731 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082F04LogY ^ 2) * q11EdgeS005G028082F04LogH4) = N3.frac (973393470935642295936103257916587838830998834612) (462770117933978885549582305560243737848951930010171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (462770117933978885549582305560243737848951930010171 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3239390825537852198847076138921706164942663510071197 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 462770117933978885549582305560243737848951930010171 + (973393470935642295936103257916587838830998834612 : Int) * 7) * (3239390825537852198847076138921706164942663510071197 : Int) = (469583872230528381621135028365659852720768921852455 : Int) * 7 * 462770117933978885549582305560243737848951930010171 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G028082F04LogY ^ 2) * q11EdgeS005G028082F04LogH4)) = N3.frac (469583872230528381621135028365659852720768921852455) (3239390825537852198847076138921706164942663510071197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3239390825537852198847076138921706164942663510071197 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3239390825537852198847076138921706164942663510071197 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (469583872230528381621135028365659852720768921852455 : Int) * 3239390825537852198847076138921706164942663510071197 = (469583872230528381621135028365659852720768921852455 : Int) * 3239390825537852198847076138921706164942663510071197 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G028082F04LogY ^ 2) * q11EdgeS005G028082F04LogH4)) = q11EdgeS005G028082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082F04LogY ^ 2) 3 2 q11EdgeS005G028082F04LogH4 q11EdgeS005G028082F04LogH3 q11EdgeS005G028082F04LogH4_exact hBridge32
theorem q11EdgeS005G028082F04LogH2_exact : hsum (q11EdgeS005G028082F04LogY ^ 2) 2 4 = q11EdgeS005G028082F04LogH2 := by
  have hBridge1 : q11EdgeS005G028082F04LogY = N3.frac (347766860211) (2546790115763) := by simp only [q11EdgeS005G028082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2546790115763 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2546790115763 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6486139893748114941072169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (347766860211 : Int) * (347766860211 : Int) * (6486139893748114941072169 : Int) = (120941789061017214964521 : Int) * 2546790115763 * 2546790115763 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogY) = N3.frac (120941789061017214964521) (6486139893748114941072169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F04LogY ^ 2) = (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogY) := pow_two q11EdgeS005G028082F04LogY
  have hBridge8 : (q11EdgeS005G028082F04LogY ^ 2) = N3.frac (120941789061017214964521) (6486139893748114941072169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F04LogH2 = N3.frac (21295103633071504119858249859380033133448205634640372464885955954484813961568) (105055710324813515025183821692819651245445812497117278621997172661563526081465) := by simp only [q11EdgeS005G028082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082F04LogH3 = N3.frac (469583872230528381621135028365659852720768921852455) (3239390825537852198847076138921706164942663510071197) := by simp only [q11EdgeS005G028082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6486139893748114941072169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3239390825537852198847076138921706164942663510071197 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (21011142064962703005036764338563930249089162499423455724399434532312705216293 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (120941789061017214964521 : Int) * (469583872230528381621135028365659852720768921852455 : Int) * (21011142064962703005036764338563930249089162499423455724399434532312705216293 : Int) = (56792313621760222964297104163220576871808627043383348097304284434421749055 : Int) * 6486139893748114941072169 * 3239390825537852198847076138921706164942663510071197 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082F04LogY ^ 2) * q11EdgeS005G028082F04LogH3) = N3.frac (56792313621760222964297104163220576871808627043383348097304284434421749055) (21011142064962703005036764338563930249089162499423455724399434532312705216293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (21011142064962703005036764338563930249089162499423455724399434532312705216293 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (105055710324813515025183821692819651245445812497117278621997172661563526081465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 21011142064962703005036764338563930249089162499423455724399434532312705216293 + (56792313621760222964297104163220576871808627043383348097304284434421749055 : Int) * 5) * (105055710324813515025183821692819651245445812497117278621997172661563526081465 : Int) = (21295103633071504119858249859380033133448205634640372464885955954484813961568 : Int) * 5 * 21011142064962703005036764338563930249089162499423455724399434532312705216293 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G028082F04LogY ^ 2) * q11EdgeS005G028082F04LogH3)) = N3.frac (21295103633071504119858249859380033133448205634640372464885955954484813961568) (105055710324813515025183821692819651245445812497117278621997172661563526081465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (105055710324813515025183821692819651245445812497117278621997172661563526081465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (105055710324813515025183821692819651245445812497117278621997172661563526081465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (21295103633071504119858249859380033133448205634640372464885955954484813961568 : Int) * 105055710324813515025183821692819651245445812497117278621997172661563526081465 = (21295103633071504119858249859380033133448205634640372464885955954484813961568 : Int) * 105055710324813515025183821692819651245445812497117278621997172661563526081465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G028082F04LogY ^ 2) * q11EdgeS005G028082F04LogH3)) = q11EdgeS005G028082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082F04LogY ^ 2) 2 3 q11EdgeS005G028082F04LogH3 q11EdgeS005G028082F04LogH2 q11EdgeS005G028082F04LogH3_exact hBridge32
theorem q11EdgeS005G028082F04LogH1_exact : hsum (q11EdgeS005G028082F04LogY ^ 2) 1 5 = q11EdgeS005G028082F04LogH1 := by
  have hBridge1 : q11EdgeS005G028082F04LogY = N3.frac (347766860211) (2546790115763) := by simp only [q11EdgeS005G028082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2546790115763 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2546790115763 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6486139893748114941072169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (347766860211 : Int) * (347766860211 : Int) * (6486139893748114941072169 : Int) = (120941789061017214964521 : Int) * 2546790115763 * 2546790115763 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogY) = N3.frac (120941789061017214964521) (6486139893748114941072169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F04LogY ^ 2) = (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogY) := pow_two q11EdgeS005G028082F04LogY
  have hBridge8 : (q11EdgeS005G028082F04LogY ^ 2) = N3.frac (120941789061017214964521) (6486139893748114941072169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F04LogH1 = N3.frac (689132437598688979697084614507074163476854690140055927345125767424164256851832985943957016818070834369) (2044218101411456022388027214182487419329492011250680100946327390025569821838438285857733583347014742755) := by simp only [q11EdgeS005G028082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082F04LogH2 = N3.frac (21295103633071504119858249859380033133448205634640372464885955954484813961568) (105055710324813515025183821692819651245445812497117278621997172661563526081465) := by simp only [q11EdgeS005G028082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6486139893748114941072169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (105055710324813515025183821692819651245445812497117278621997172661563526081465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (681406033803818674129342404727495806443164003750226700315442463341856607279479428619244527782338247585 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (120941789061017214964521 : Int) * (21295103633071504119858249859380033133448205634640372464885955954484813961568 : Int) * (681406033803818674129342404727495806443164003750226700315442463341856607279479428619244527782338247585 : Int) = (2575467931623435189247403259859452344563562129943075676561101360769216524117852441570829678577528928 : Int) * 6486139893748114941072169 * 105055710324813515025183821692819651245445812497117278621997172661563526081465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082F04LogY ^ 2) * q11EdgeS005G028082F04LogH2) = N3.frac (2575467931623435189247403259859452344563562129943075676561101360769216524117852441570829678577528928) (681406033803818674129342404727495806443164003750226700315442463341856607279479428619244527782338247585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (681406033803818674129342404727495806443164003750226700315442463341856607279479428619244527782338247585 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2044218101411456022388027214182487419329492011250680100946327390025569821838438285857733583347014742755 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 681406033803818674129342404727495806443164003750226700315442463341856607279479428619244527782338247585 + (2575467931623435189247403259859452344563562129943075676561101360769216524117852441570829678577528928 : Int) * 3) * (2044218101411456022388027214182487419329492011250680100946327390025569821838438285857733583347014742755 : Int) = (689132437598688979697084614507074163476854690140055927345125767424164256851832985943957016818070834369 : Int) * 3 * 681406033803818674129342404727495806443164003750226700315442463341856607279479428619244527782338247585 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G028082F04LogY ^ 2) * q11EdgeS005G028082F04LogH2)) = N3.frac (689132437598688979697084614507074163476854690140055927345125767424164256851832985943957016818070834369) (2044218101411456022388027214182487419329492011250680100946327390025569821838438285857733583347014742755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2044218101411456022388027214182487419329492011250680100946327390025569821838438285857733583347014742755 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2044218101411456022388027214182487419329492011250680100946327390025569821838438285857733583347014742755 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (689132437598688979697084614507074163476854690140055927345125767424164256851832985943957016818070834369 : Int) * 2044218101411456022388027214182487419329492011250680100946327390025569821838438285857733583347014742755 = (689132437598688979697084614507074163476854690140055927345125767424164256851832985943957016818070834369 : Int) * 2044218101411456022388027214182487419329492011250680100946327390025569821838438285857733583347014742755 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G028082F04LogY ^ 2) * q11EdgeS005G028082F04LogH2)) = q11EdgeS005G028082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082F04LogY ^ 2) 1 4 q11EdgeS005G028082F04LogH2 q11EdgeS005G028082F04LogH1 q11EdgeS005G028082F04LogH2_exact hBridge32
theorem q11EdgeS005G028082F04LogH0_exact : hsum (q11EdgeS005G028082F04LogY ^ 2) 0 6 = q11EdgeS005G028082F04LogH0 := by
  have hBridge1 : q11EdgeS005G028082F04LogY = N3.frac (347766860211) (2546790115763) := by simp only [q11EdgeS005G028082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2546790115763 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2546790115763 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6486139893748114941072169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (347766860211 : Int) * (347766860211 : Int) * (6486139893748114941072169 : Int) = (120941789061017214964521 : Int) * 2546790115763 * 2546790115763 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogY) = N3.frac (120941789061017214964521) (6486139893748114941072169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F04LogY ^ 2) = (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogY) := pow_two q11EdgeS005G028082F04LogY
  have hBridge8 : (q11EdgeS005G028082F04LogY ^ 2) = N3.frac (120941789061017214964521) (6486139893748114941072169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F04LogH0 = N3.frac (4447476496330013289948436901784656241193450528365799022190272500331448008068084840896552747957813109056242085373697345542435948) (4419694859695624872834059018184121353535961640187700712083868375057568267748018607962394211913923510731258505664619236474961865) := by simp only [q11EdgeS005G028082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082F04LogH1 = N3.frac (689132437598688979697084614507074163476854690140055927345125767424164256851832985943957016818070834369) (2044218101411456022388027214182487419329492011250680100946327390025569821838438285857733583347014742755) := by simp only [q11EdgeS005G028082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6486139893748114941072169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2044218101411456022388027214182487419329492011250680100946327390025569821838438285857733583347014742755 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4419694859695624872834059018184121353535961640187700712083868375057568267748018607962394211913923510731258505664619236474961865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (120941789061017214964521 : Int) * (689132437598688979697084614507074163476854690140055927345125767424164256851832985943957016818070834369 : Int) * (4419694859695624872834059018184121353535961640187700712083868375057568267748018607962394211913923510731258505664619236474961865 : Int) = (27781636634388417114377883600534887657488888178098310106404125273879740320066232934158536043889598324983579709078109067474083 : Int) * 6486139893748114941072169 * 2044218101411456022388027214182487419329492011250680100946327390025569821838438285857733583347014742755 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082F04LogY ^ 2) * q11EdgeS005G028082F04LogH1) = N3.frac (27781636634388417114377883600534887657488888178098310106404125273879740320066232934158536043889598324983579709078109067474083) (4419694859695624872834059018184121353535961640187700712083868375057568267748018607962394211913923510731258505664619236474961865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4419694859695624872834059018184121353535961640187700712083868375057568267748018607962394211913923510731258505664619236474961865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4419694859695624872834059018184121353535961640187700712083868375057568267748018607962394211913923510731258505664619236474961865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4419694859695624872834059018184121353535961640187700712083868375057568267748018607962394211913923510731258505664619236474961865 + (27781636634388417114377883600534887657488888178098310106404125273879740320066232934158536043889598324983579709078109067474083 : Int) * 1) * (4419694859695624872834059018184121353535961640187700712083868375057568267748018607962394211913923510731258505664619236474961865 : Int) = (4447476496330013289948436901784656241193450528365799022190272500331448008068084840896552747957813109056242085373697345542435948 : Int) * 1 * 4419694859695624872834059018184121353535961640187700712083868375057568267748018607962394211913923510731258505664619236474961865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G028082F04LogY ^ 2) * q11EdgeS005G028082F04LogH1)) = N3.frac (4447476496330013289948436901784656241193450528365799022190272500331448008068084840896552747957813109056242085373697345542435948) (4419694859695624872834059018184121353535961640187700712083868375057568267748018607962394211913923510731258505664619236474961865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4419694859695624872834059018184121353535961640187700712083868375057568267748018607962394211913923510731258505664619236474961865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4419694859695624872834059018184121353535961640187700712083868375057568267748018607962394211913923510731258505664619236474961865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4447476496330013289948436901784656241193450528365799022190272500331448008068084840896552747957813109056242085373697345542435948 : Int) * 4419694859695624872834059018184121353535961640187700712083868375057568267748018607962394211913923510731258505664619236474961865 = (4447476496330013289948436901784656241193450528365799022190272500331448008068084840896552747957813109056242085373697345542435948 : Int) * 4419694859695624872834059018184121353535961640187700712083868375057568267748018607962394211913923510731258505664619236474961865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G028082F04LogY ^ 2) * q11EdgeS005G028082F04LogH1)) = q11EdgeS005G028082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082F04LogY ^ 2) 0 5 q11EdgeS005G028082F04LogH1 q11EdgeS005G028082F04LogH0 q11EdgeS005G028082F04LogH1_exact hBridge32
theorem q11EdgeS005G028082F04LogP0_exact : (q11EdgeS005G028082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G028082F04LogP0 := by
  have hBridge1 : q11EdgeS005G028082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G028082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G028082F04LogP1_exact : (q11EdgeS005G028082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G028082F04LogP1 := by
  have hBridge1 : q11EdgeS005G028082F04LogP1 = N3.frac (120941789061017214964521) (6486139893748114941072169) := by simp only [q11EdgeS005G028082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F04LogY = N3.frac (347766860211) (2546790115763) := by simp only [q11EdgeS005G028082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2546790115763 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2546790115763 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6486139893748114941072169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (347766860211 : Int) * (347766860211 : Int) * (6486139893748114941072169 : Int) = (120941789061017214964521 : Int) * 2546790115763 * 2546790115763 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogY) = N3.frac (120941789061017214964521) (6486139893748114941072169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F04LogY ^ 2) = (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogY) := pow_two q11EdgeS005G028082F04LogY
  have hBridge10 : (q11EdgeS005G028082F04LogY ^ 2) = N3.frac (120941789061017214964521) (6486139893748114941072169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6486139893748114941072169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6486139893748114941072169 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (120941789061017214964521 : Int) * (6486139893748114941072169 : Int) = (120941789061017214964521 : Int) * 1 * 6486139893748114941072169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F04LogP0 * (q11EdgeS005G028082F04LogY ^ 2)) = N3.frac (120941789061017214964521) (6486139893748114941072169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6486139893748114941072169 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6486139893748114941072169 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (120941789061017214964521 : Int) * 6486139893748114941072169 = (120941789061017214964521 : Int) * 6486139893748114941072169 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082F04LogP0 * (q11EdgeS005G028082F04LogY ^ 2)) = q11EdgeS005G028082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F04LogY ^ 2) 0 q11EdgeS005G028082F04LogP0 q11EdgeS005G028082F04LogP1 q11EdgeS005G028082F04LogP0_exact hBridge19
theorem q11EdgeS005G028082F04LogP2_exact : (q11EdgeS005G028082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G028082F04LogP2 := by
  have hBridge1 : q11EdgeS005G028082F04LogP2 = N3.frac (14626916341279583278936583058164565459288759441) (42070010721270807777234755050931248895359266364561) := by simp only [q11EdgeS005G028082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082F04LogP1 = N3.frac (120941789061017214964521) (6486139893748114941072169) := by simp only [q11EdgeS005G028082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F04LogY = N3.frac (347766860211) (2546790115763) := by simp only [q11EdgeS005G028082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2546790115763 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2546790115763 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6486139893748114941072169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (347766860211 : Int) * (347766860211 : Int) * (6486139893748114941072169 : Int) = (120941789061017214964521 : Int) * 2546790115763 * 2546790115763 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogY) = N3.frac (120941789061017214964521) (6486139893748114941072169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F04LogY ^ 2) = (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogY) := pow_two q11EdgeS005G028082F04LogY
  have hBridge10 : (q11EdgeS005G028082F04LogY ^ 2) = N3.frac (120941789061017214964521) (6486139893748114941072169) := hBridge9.trans hBridge8
  have hInt11 : (6486139893748114941072169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6486139893748114941072169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (42070010721270807777234755050931248895359266364561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (120941789061017214964521 : Int) * (120941789061017214964521 : Int) * (42070010721270807777234755050931248895359266364561 : Int) = (14626916341279583278936583058164565459288759441 : Int) * 6486139893748114941072169 * 6486139893748114941072169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F04LogP1 * (q11EdgeS005G028082F04LogY ^ 2)) = N3.frac (14626916341279583278936583058164565459288759441) (42070010721270807777234755050931248895359266364561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42070010721270807777234755050931248895359266364561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (42070010721270807777234755050931248895359266364561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14626916341279583278936583058164565459288759441 : Int) * 42070010721270807777234755050931248895359266364561 = (14626916341279583278936583058164565459288759441 : Int) * 42070010721270807777234755050931248895359266364561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082F04LogP1 * (q11EdgeS005G028082F04LogY ^ 2)) = q11EdgeS005G028082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F04LogY ^ 2) 1 q11EdgeS005G028082F04LogP1 q11EdgeS005G028082F04LogP2 q11EdgeS005G028082F04LogP1_exact hBridge19
theorem q11EdgeS005G028082F04LogP3_exact : (q11EdgeS005G028082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G028082F04LogP3 := by
  have hBridge1 : q11EdgeS005G028082F04LogP3 = N3.frac (1769005430760181049592997715770533727725983000075555312964670918792761) (272871974869645493571906030370960133105054058434070853563629019900165002809) := by simp only [q11EdgeS005G028082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082F04LogP2 = N3.frac (14626916341279583278936583058164565459288759441) (42070010721270807777234755050931248895359266364561) := by simp only [q11EdgeS005G028082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F04LogY = N3.frac (347766860211) (2546790115763) := by simp only [q11EdgeS005G028082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2546790115763 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2546790115763 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6486139893748114941072169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (347766860211 : Int) * (347766860211 : Int) * (6486139893748114941072169 : Int) = (120941789061017214964521 : Int) * 2546790115763 * 2546790115763 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogY) = N3.frac (120941789061017214964521) (6486139893748114941072169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F04LogY ^ 2) = (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogY) := pow_two q11EdgeS005G028082F04LogY
  have hBridge10 : (q11EdgeS005G028082F04LogY ^ 2) = N3.frac (120941789061017214964521) (6486139893748114941072169) := hBridge9.trans hBridge8
  have hInt11 : (42070010721270807777234755050931248895359266364561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6486139893748114941072169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (272871974869645493571906030370960133105054058434070853563629019900165002809 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14626916341279583278936583058164565459288759441 : Int) * (120941789061017214964521 : Int) * (272871974869645493571906030370960133105054058434070853563629019900165002809 : Int) = (1769005430760181049592997715770533727725983000075555312964670918792761 : Int) * 42070010721270807777234755050931248895359266364561 * 6486139893748114941072169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F04LogP2 * (q11EdgeS005G028082F04LogY ^ 2)) = N3.frac (1769005430760181049592997715770533727725983000075555312964670918792761) (272871974869645493571906030370960133105054058434070853563629019900165002809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (272871974869645493571906030370960133105054058434070853563629019900165002809 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (272871974869645493571906030370960133105054058434070853563629019900165002809 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1769005430760181049592997715770533727725983000075555312964670918792761 : Int) * 272871974869645493571906030370960133105054058434070853563629019900165002809 = (1769005430760181049592997715770533727725983000075555312964670918792761 : Int) * 272871974869645493571906030370960133105054058434070853563629019900165002809 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082F04LogP2 * (q11EdgeS005G028082F04LogY ^ 2)) = q11EdgeS005G028082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F04LogY ^ 2) 2 q11EdgeS005G028082F04LogP2 q11EdgeS005G028082F04LogP3 q11EdgeS005G028082F04LogP2_exact hBridge19
theorem q11EdgeS005G028082F04LogP4_exact : (q11EdgeS005G028082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G028082F04LogP4 := by
  have hBridge1 : q11EdgeS005G028082F04LogP4 = N3.frac (213946681654791710743773902482203003175188866984309794394367218630947221496980878852766632481) (1769885802087840712024265986305183912839387022727861559260889515173653525401245269140894877356722721) := by simp only [q11EdgeS005G028082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082F04LogP3 = N3.frac (1769005430760181049592997715770533727725983000075555312964670918792761) (272871974869645493571906030370960133105054058434070853563629019900165002809) := by simp only [q11EdgeS005G028082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F04LogY = N3.frac (347766860211) (2546790115763) := by simp only [q11EdgeS005G028082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2546790115763 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2546790115763 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6486139893748114941072169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (347766860211 : Int) * (347766860211 : Int) * (6486139893748114941072169 : Int) = (120941789061017214964521 : Int) * 2546790115763 * 2546790115763 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogY) = N3.frac (120941789061017214964521) (6486139893748114941072169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F04LogY ^ 2) = (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogY) := pow_two q11EdgeS005G028082F04LogY
  have hBridge10 : (q11EdgeS005G028082F04LogY ^ 2) = N3.frac (120941789061017214964521) (6486139893748114941072169) := hBridge9.trans hBridge8
  have hInt11 : (272871974869645493571906030370960133105054058434070853563629019900165002809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6486139893748114941072169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1769885802087840712024265986305183912839387022727861559260889515173653525401245269140894877356722721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1769005430760181049592997715770533727725983000075555312964670918792761 : Int) * (120941789061017214964521 : Int) * (1769885802087840712024265986305183912839387022727861559260889515173653525401245269140894877356722721 : Int) = (213946681654791710743773902482203003175188866984309794394367218630947221496980878852766632481 : Int) * 272871974869645493571906030370960133105054058434070853563629019900165002809 * 6486139893748114941072169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F04LogP3 * (q11EdgeS005G028082F04LogY ^ 2)) = N3.frac (213946681654791710743773902482203003175188866984309794394367218630947221496980878852766632481) (1769885802087840712024265986305183912839387022727861559260889515173653525401245269140894877356722721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1769885802087840712024265986305183912839387022727861559260889515173653525401245269140894877356722721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1769885802087840712024265986305183912839387022727861559260889515173653525401245269140894877356722721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (213946681654791710743773902482203003175188866984309794394367218630947221496980878852766632481 : Int) * 1769885802087840712024265986305183912839387022727861559260889515173653525401245269140894877356722721 = (213946681654791710743773902482203003175188866984309794394367218630947221496980878852766632481 : Int) * 1769885802087840712024265986305183912839387022727861559260889515173653525401245269140894877356722721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082F04LogP3 * (q11EdgeS005G028082F04LogY ^ 2)) = q11EdgeS005G028082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F04LogY ^ 2) 3 q11EdgeS005G028082F04LogP3 q11EdgeS005G028082F04LogP4 q11EdgeS005G028082F04LogP3_exact hBridge19
theorem q11EdgeS005G028082F04LogP5_exact : (q11EdgeS005G028082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G028082F04LogP5 := by
  have hBridge1 : q11EdgeS005G028082F04LogP5 = N3.frac (25875094442998420585198903653949478878847282018185562877012449483611459905262883305172391796114478867101853061206601) (11479726908300324345023529917361354165028471792695326524893164610539138357787061319382842108867333794107164949778231783051849) := by simp only [q11EdgeS005G028082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082F04LogP4 = N3.frac (213946681654791710743773902482203003175188866984309794394367218630947221496980878852766632481) (1769885802087840712024265986305183912839387022727861559260889515173653525401245269140894877356722721) := by simp only [q11EdgeS005G028082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F04LogY = N3.frac (347766860211) (2546790115763) := by simp only [q11EdgeS005G028082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2546790115763 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2546790115763 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6486139893748114941072169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (347766860211 : Int) * (347766860211 : Int) * (6486139893748114941072169 : Int) = (120941789061017214964521 : Int) * 2546790115763 * 2546790115763 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogY) = N3.frac (120941789061017214964521) (6486139893748114941072169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F04LogY ^ 2) = (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogY) := pow_two q11EdgeS005G028082F04LogY
  have hBridge10 : (q11EdgeS005G028082F04LogY ^ 2) = N3.frac (120941789061017214964521) (6486139893748114941072169) := hBridge9.trans hBridge8
  have hInt11 : (1769885802087840712024265986305183912839387022727861559260889515173653525401245269140894877356722721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6486139893748114941072169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11479726908300324345023529917361354165028471792695326524893164610539138357787061319382842108867333794107164949778231783051849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (213946681654791710743773902482203003175188866984309794394367218630947221496980878852766632481 : Int) * (120941789061017214964521 : Int) * (11479726908300324345023529917361354165028471792695326524893164610539138357787061319382842108867333794107164949778231783051849 : Int) = (25875094442998420585198903653949478878847282018185562877012449483611459905262883305172391796114478867101853061206601 : Int) * 1769885802087840712024265986305183912839387022727861559260889515173653525401245269140894877356722721 * 6486139893748114941072169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F04LogP4 * (q11EdgeS005G028082F04LogY ^ 2)) = N3.frac (25875094442998420585198903653949478878847282018185562877012449483611459905262883305172391796114478867101853061206601) (11479726908300324345023529917361354165028471792695326524893164610539138357787061319382842108867333794107164949778231783051849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11479726908300324345023529917361354165028471792695326524893164610539138357787061319382842108867333794107164949778231783051849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11479726908300324345023529917361354165028471792695326524893164610539138357787061319382842108867333794107164949778231783051849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (25875094442998420585198903653949478878847282018185562877012449483611459905262883305172391796114478867101853061206601 : Int) * 11479726908300324345023529917361354165028471792695326524893164610539138357787061319382842108867333794107164949778231783051849 = (25875094442998420585198903653949478878847282018185562877012449483611459905262883305172391796114478867101853061206601 : Int) * 11479726908300324345023529917361354165028471792695326524893164610539138357787061319382842108867333794107164949778231783051849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082F04LogP4 * (q11EdgeS005G028082F04LogY ^ 2)) = q11EdgeS005G028082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F04LogY ^ 2) 4 q11EdgeS005G028082F04LogP4 q11EdgeS005G028082F04LogP5 q11EdgeS005G028082F04LogP4_exact hBridge19
theorem q11EdgeS005G028082F04LogP6_exact : (q11EdgeS005G028082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G028082F04LogP6 := by
  have hBridge1 : q11EdgeS005G028082F04LogP6 = N3.frac (3129380214059013709604099726511653249300553594217002506244512297059577744348898352500036013403800928493533387550017422957333687877666003121) (74459114669260441778623903389579740381687403852882814375018980758386927434180955890390969687701274275551672228248565137720648907034861024126977890481) := by simp only [q11EdgeS005G028082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082F04LogP5 = N3.frac (25875094442998420585198903653949478878847282018185562877012449483611459905262883305172391796114478867101853061206601) (11479726908300324345023529917361354165028471792695326524893164610539138357787061319382842108867333794107164949778231783051849) := by simp only [q11EdgeS005G028082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F04LogY = N3.frac (347766860211) (2546790115763) := by simp only [q11EdgeS005G028082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2546790115763 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2546790115763 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6486139893748114941072169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (347766860211 : Int) * (347766860211 : Int) * (6486139893748114941072169 : Int) = (120941789061017214964521 : Int) * 2546790115763 * 2546790115763 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogY) = N3.frac (120941789061017214964521) (6486139893748114941072169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F04LogY ^ 2) = (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogY) := pow_two q11EdgeS005G028082F04LogY
  have hBridge10 : (q11EdgeS005G028082F04LogY ^ 2) = N3.frac (120941789061017214964521) (6486139893748114941072169) := hBridge9.trans hBridge8
  have hInt11 : (11479726908300324345023529917361354165028471792695326524893164610539138357787061319382842108867333794107164949778231783051849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6486139893748114941072169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (74459114669260441778623903389579740381687403852882814375018980758386927434180955890390969687701274275551672228248565137720648907034861024126977890481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (25875094442998420585198903653949478878847282018185562877012449483611459905262883305172391796114478867101853061206601 : Int) * (120941789061017214964521 : Int) * (74459114669260441778623903389579740381687403852882814375018980758386927434180955890390969687701274275551672228248565137720648907034861024126977890481 : Int) = (3129380214059013709604099726511653249300553594217002506244512297059577744348898352500036013403800928493533387550017422957333687877666003121 : Int) * 11479726908300324345023529917361354165028471792695326524893164610539138357787061319382842108867333794107164949778231783051849 * 6486139893748114941072169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F04LogP5 * (q11EdgeS005G028082F04LogY ^ 2)) = N3.frac (3129380214059013709604099726511653249300553594217002506244512297059577744348898352500036013403800928493533387550017422957333687877666003121) (74459114669260441778623903389579740381687403852882814375018980758386927434180955890390969687701274275551672228248565137720648907034861024126977890481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (74459114669260441778623903389579740381687403852882814375018980758386927434180955890390969687701274275551672228248565137720648907034861024126977890481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (74459114669260441778623903389579740381687403852882814375018980758386927434180955890390969687701274275551672228248565137720648907034861024126977890481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3129380214059013709604099726511653249300553594217002506244512297059577744348898352500036013403800928493533387550017422957333687877666003121 : Int) * 74459114669260441778623903389579740381687403852882814375018980758386927434180955890390969687701274275551672228248565137720648907034861024126977890481 = (3129380214059013709604099726511653249300553594217002506244512297059577744348898352500036013403800928493533387550017422957333687877666003121 : Int) * 74459114669260441778623903389579740381687403852882814375018980758386927434180955890390969687701274275551672228248565137720648907034861024126977890481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082F04LogP5 * (q11EdgeS005G028082F04LogY ^ 2)) = q11EdgeS005G028082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F04LogY ^ 2) 5 q11EdgeS005G028082F04LogP5 q11EdgeS005G028082F04LogP6 q11EdgeS005G028082F04LogP5_exact hBridge19
def q11EdgeS005G028082F04LogPositive : QI := ⟨((837664996239 : Rat) / 274877906944), ((418832498123 : Rat) / 137438953472)⟩
theorem q11EdgeS005G028082F04LogPositive_exact : logPos q11EdgeS005G028082F04LogArgument q11EdgeS005G028082F04LogK = q11EdgeS005G028082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G028082F04LogArgument q11EdgeS005G028082F04LogK q11EdgeS005G028082F04LogDown q11EdgeS005G028082F04LogUp q11EdgeS005G028082F04LogY q11EdgeS005G028082F04LogH0 q11EdgeS005G028082F04LogP6 q11EdgeS005G028082F04LogPositive
    q11EdgeS005G028082F04LogDown_exact q11EdgeS005G028082F04LogUp_exact q11EdgeS005G028082F04LogY_exact q11EdgeS005G028082F04LogH0_exact q11EdgeS005G028082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082F04LogDown = N3.frac (1447278487987) (1099511627776) := by simp only [q11EdgeS005G028082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082F04LogUp = N3.frac (361819621997) (274877906944) := by simp only [q11EdgeS005G028082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G028082F04LogY = N3.frac (347766860211) (2546790115763) := by simp only [q11EdgeS005G028082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G028082F04LogH0 = N3.frac (4447476496330013289948436901784656241193450528365799022190272500331448008068084840896552747957813109056242085373697345542435948) (4419694859695624872834059018184121353535961640187700712083868375057568267748018607962394211913923510731258505664619236474961865) := by simp only [q11EdgeS005G028082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G028082F04LogP6 = N3.frac (3129380214059013709604099726511653249300553594217002506244512297059577744348898352500036013403800928493533387550017422957333687877666003121) (74459114669260441778623903389579740381687403852882814375018980758386927434180955890390969687701274275551672228248565137720648907034861024126977890481) := by simp only [q11EdgeS005G028082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1447278487987 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G028082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2546790115763 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2546790115763 ≤ (347766860211 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G028082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2546790115763 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4419694859695624872834059018184121353535961640187700712083868375057568267748018607962394211913923510731258505664619236474961865 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11256035183361356512829675320810312544020291994997161649576872671877718990407251689886424068510902411686789222424274016515384800214360377995 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (347766860211 : Int) * (4447476496330013289948436901784656241193450528365799022190272500331448008068084840896552747957813109056242085373697345542435948 : Int) * (11256035183361356512829675320810312544020291994997161649576872671877718990407251689886424068510902411686789222424274016515384800214360377995 : Int) = (1546684936990907786329270267420898483455811409706932918823364983666764130589028061034559635410832707222425439441129732463478086296537265028 : Int) * 2546790115763 * 4419694859695624872834059018184121353535961640187700712083868375057568267748018607962394211913923510731258505664619236474961865 := by decide +kernel
  have hBridge21 : (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogH0) = N3.frac (1546684936990907786329270267420898483455811409706932918823364983666764130589028061034559635410832707222425439441129732463478086296537265028) (11256035183361356512829675320810312544020291994997161649576872671877718990407251689886424068510902411686789222424274016515384800214360377995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (11256035183361356512829675320810312544020291994997161649576872671877718990407251689886424068510902411686789222424274016515384800214360377995 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11256035183361356512829675320810312544020291994997161649576872671877718990407251689886424068510902411686789222424274016515384800214360377995 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (1546684936990907786329270267420898483455811409706932918823364983666764130589028061034559635410832707222425439441129732463478086296537265028 : Int) * (11256035183361356512829675320810312544020291994997161649576872671877718990407251689886424068510902411686789222424274016515384800214360377995 : Int) = (3093369873981815572658540534841796966911622819413865837646729967333528261178056122069119270821665414444850878882259464926956172593074530056 : Int) * 1 * 11256035183361356512829675320810312544020291994997161649576872671877718990407251689886424068510902411686789222424274016515384800214360377995 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogH0)) = N3.frac (3093369873981815572658540534841796966911622819413865837646729967333528261178056122069119270821665414444850878882259464926956172593074530056) (11256035183361356512829675320810312544020291994997161649576872671877718990407251689886424068510902411686789222424274016515384800214360377995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2546790115763 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (74459114669260441778623903389579740381687403852882814375018980758386927434180955890390969687701274275551672228248565137720648907034861024126977890481 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (189631737268136291974978092532386715094597149063762355043427830500974512453243597215178814430270552269594857274869395365834217467902793132712962757709447525752003 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (347766860211 : Int) * (3129380214059013709604099726511653249300553594217002506244512297059577744348898352500036013403800928493533387550017422957333687877666003121 : Int) * (189631737268136291974978092532386715094597149063762355043427830500974512453243597215178814430270552269594857274869395365834217467902793132712962757709447525752003 : Int) = (1088294731449730277652421497742281446212009555324977928588571962597388679757670028565728226645865359795482632405568196900217526849433378176327896718531 : Int) * 2546790115763 * 74459114669260441778623903389579740381687403852882814375018980758386927434180955890390969687701274275551672228248565137720648907034861024126977890481 := by decide +kernel
  have hBridge31 : (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogP6) = N3.frac (1088294731449730277652421497742281446212009555324977928588571962597388679757670028565728226645865359795482632405568196900217526849433378176327896718531) (189631737268136291974978092532386715094597149063762355043427830500974512453243597215178814430270552269594857274869395365834217467902793132712962757709447525752003) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2546790115763 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2546790115763 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6486139893748114941072169 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (347766860211 : Int) * (347766860211 : Int) * (6486139893748114941072169 : Int) = (120941789061017214964521 : Int) * 2546790115763 * 2546790115763 := by decide +kernel
  have hBridge36 : (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogY) = N3.frac (120941789061017214964521) (6486139893748114941072169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G028082F04LogY ^ 2) = (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogY) := pow_two q11EdgeS005G028082F04LogY
  have hBridge38 : (q11EdgeS005G028082F04LogY ^ 2) = N3.frac (120941789061017214964521) (6486139893748114941072169) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6486139893748114941072169 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6486139893748114941072169 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6486139893748114941072169 - (120941789061017214964521 : Int) * 1) * (6486139893748114941072169 : Int) = (6365198104687097726107648 : Int) * 1 * 6486139893748114941072169 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G028082F04LogY ^ 2)) = N3.frac (6365198104687097726107648) (6486139893748114941072169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (189631737268136291974978092532386715094597149063762355043427830500974512453243597215178814430270552269594857274869395365834217467902793132712962757709447525752003 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6486139893748114941072169 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (186095828092007779225472134541860873228533907167175368492533693173614554726954308317075308052300106856769301900850892403331112694335067691321030630437247806078976 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6365198104687097726107648 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1088294731449730277652421497742281446212009555324977928588571962597388679757670028565728226645865359795482632405568196900217526849433378176327896718531 : Int) * 6486139893748114941072169 * (186095828092007779225472134541860873228533907167175368492533693173614554726954308317075308052300106856769301900850892403331112694335067691321030630437247806078976 : Int) = (1088294731449730277652421497742281446212009555324977928588571962597388679757670028565728226645865359795482632405568196900217526849433378176327896718531 : Int) * 189631737268136291974978092532386715094597149063762355043427830500974512453243597215178814430270552269594857274869395365834217467902793132712962757709447525752003 * (6365198104687097726107648 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogP6) / ((1 : Rat) - (q11EdgeS005G028082F04LogY ^ 2))) = N3.frac (1088294731449730277652421497742281446212009555324977928588571962597388679757670028565728226645865359795482632405568196900217526849433378176327896718531) (186095828092007779225472134541860873228533907167175368492533693173614554726954308317075308052300106856769301900850892403331112694335067691321030630437247806078976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (186095828092007779225472134541860873228533907167175368492533693173614554726954308317075308052300106856769301900850892403331112694335067691321030630437247806078976 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (93047914046003889612736067270930436614266953583587684246266846586807277363477154158537654026150053428384650950425446201665556347167533845660515315218623903039488 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (1088294731449730277652421497742281446212009555324977928588571962597388679757670028565728226645865359795482632405568196900217526849433378176327896718531 : Int) * (93047914046003889612736067270930436614266953583587684246266846586807277363477154158537654026150053428384650950425446201665556347167533845660515315218623903039488 : Int) = (1088294731449730277652421497742281446212009555324977928588571962597388679757670028565728226645865359795482632405568196900217526849433378176327896718531 : Int) * 1 * 186095828092007779225472134541860873228533907167175368492533693173614554726954308317075308052300106856769301900850892403331112694335067691321030630437247806078976 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogP6) / ((1 : Rat) - (q11EdgeS005G028082F04LogY ^ 2)))) = N3.frac (1088294731449730277652421497742281446212009555324977928588571962597388679757670028565728226645865359795482632405568196900217526849433378176327896718531) (93047914046003889612736067270930436614266953583587684246266846586807277363477154158537654026150053428384650950425446201665556347167533845660515315218623903039488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS005G028082F04LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G028082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G028082F04LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G028082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((361819621997 : Int) * 1099511627776 - (1447278487987 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G028082F04LogUp - q11EdgeS005G028082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1447278487987 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1447278487987 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1447278487987 : Int) = (1 : Int) * 1099511627776 * (1447278487987 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G028082F04LogUp - q11EdgeS005G028082F04LogDown) / q11EdgeS005G028082F04LogDown) = N3.frac (1) (1447278487987) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (11256035183361356512829675320810312544020291994997161649576872671877718990407251689886424068510902411686789222424274016515384800214360377995 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (93047914046003889612736067270930436614266953583587684246266846586807277363477154158537654026150053428384650950425446201665556347167533845660515315218623903039488 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (35823446907711497500903385899308218096492777129681258434812735935920801784938704351036996800067770569928090615913796787641239193659500530579298396359170202670202880 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((3093369873981815572658540534841796966911622819413865837646729967333528261178056122069119270821665414444850878882259464926956172593074530056 : Int) * 93047914046003889612736067270930436614266953583587684246266846586807277363477154158537654026150053428384650950425446201665556347167533845660515315218623903039488 - (1088294731449730277652421497742281446212009555324977928588571962597388679757670028565728226645865359795482632405568196900217526849433378176327896718531 : Int) * 11256035183361356512829675320810312544020291994997161649576872671877718990407251689886424068510902411686789222424274016515384800214360377995) * (35823446907711497500903385899308218096492777129681258434812735935920801784938704351036996800067770569928090615913796787641239193659500530579298396359170202670202880 : Int) = (9844956029063615938385165631754626449605712314663174452791091324019286397031453545261120355210841067431131854422442594130044812085286537869950261822761529597099709 : Int) * 11256035183361356512829675320810312544020291994997161649576872671877718990407251689886424068510902411686789222424274016515384800214360377995 * 93047914046003889612736067270930436614266953583587684246266846586807277363477154158537654026150053428384650950425446201665556347167533845660515315218623903039488 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogP6) / ((1 : Rat) - (q11EdgeS005G028082F04LogY ^ 2))))) = N3.frac (9844956029063615938385165631754626449605712314663174452791091324019286397031453545261120355210841067431131854422442594130044812085286537869950261822761529597099709) (35823446907711497500903385899308218096492777129681258434812735935920801784938704351036996800067770569928090615913796787641239193659500530579298396359170202670202880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G028082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (35823446907711497500903385899308218096492777129681258434812735935920801784938704351036996800067770569928090615913796787641239193659500530579298396359170202670202880 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (3416390124102735281076754178934881028794553482978940814477227777092056444639082369903278045660759980194863378135089567913173598638486912782602157245556850688000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((9844956029063615938385165631754626449605712314663174452791091324019286397031453545261120355210841067431131854422442594130044812085286537869950261822761529597099709 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 35823446907711497500903385899308218096492777129681258434812735935920801784938704351036996800067770569928090615913796787641239193659500530579298396359170202670202880) * (3416390124102735281076754178934881028794553482978940814477227777092056444639082369903278045660759980194863378135089567913173598638486912782602157245556850688000000000000000000000 : Int) = (10411132899965293805712321131899902569283088464647071475419779953743036120574409950395406034339601365783240682662381420267852801615490962726596307528485254792885585384144497393709 : Int) * 35823446907711497500903385899308218096492777129681258434812735935920801784938704351036996800067770569928090615913796787641239193659500530579298396359170202670202880 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogP6) / ((1 : Rat) - (q11EdgeS005G028082F04LogY ^ 2))))) + ((q11EdgeS005G028082F04LogK : Rat) * L2.lo)) = N3.frac (10411132899965293805712321131899902569283088464647071475419779953743036120574409950395406034339601365783240682662381420267852801615490962726596307528485254792885585384144497393709) (3416390124102735281076754178934881028794553482978940814477227777092056444639082369903278045660759980194863378135089567913173598638486912782602157245556850688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (11256035183361356512829675320810312544020291994997161649576872671877718990407251689886424068510902411686789222424274016515384800214360377995 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (93047914046003889612736067270930436614266953583587684246266846586807277363477154158537654026150053428384650950425446201665556347167533845660515315218623903039488 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (35823446907711497500903385899308218096492777129681258434812735935920801784938704351036996800067770569928090615913796787641239193659500530579298396359170202670202880 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((3093369873981815572658540534841796966911622819413865837646729967333528261178056122069119270821665414444850878882259464926956172593074530056 : Int) * 93047914046003889612736067270930436614266953583587684246266846586807277363477154158537654026150053428384650950425446201665556347167533845660515315218623903039488 + (1088294731449730277652421497742281446212009555324977928588571962597388679757670028565728226645865359795482632405568196900217526849433378176327896718531 : Int) * 11256035183361356512829675320810312544020291994997161649576872671877718990407251689886424068510902411686789222424274016515384800214360377995) * (35823446907711497500903385899308218096492777129681258434812735935920801784938704351036996800067770569928090615913796787641239193659500530579298396359170202670202880 : Int) = (9844956029901602881601457945546991002867269028246421810391324329032486808231442828674526277206451801948448181464964221082332323698454033544013963018534010070368579 : Int) * 11256035183361356512829675320810312544020291994997161649576872671877718990407251689886424068510902411686789222424274016515384800214360377995 * 93047914046003889612736067270930436614266953583587684246266846586807277363477154158537654026150053428384650950425446201665556347167533845660515315218623903039488 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogP6) / ((1 : Rat) - (q11EdgeS005G028082F04LogY ^ 2))))) = N3.frac (9844956029901602881601457945546991002867269028246421810391324329032486808231442828674526277206451801948448181464964221082332323698454033544013963018534010070368579) (35823446907711497500903385899308218096492777129681258434812735935920801784938704351036996800067770569928090615913796787641239193659500530579298396359170202670202880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (35823446907711497500903385899308218096492777129681258434812735935920801784938704351036996800067770569928090615913796787641239193659500530579298396359170202670202880 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1447278487987 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (35823446907711497500903385899308218096492777129681258434812735935920801784938704351036996800067770569928090615913796787641239193659500530579298396359170202670202880 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((9844956029901602881601457945546991002867269028246421810391324329032486808231442828674526277206451801948448181464964221082332323698454033544013963018534010070368579 : Int) * 1447278487987 + (1 : Int) * 35823446907711497500903385899308218096492777129681258434812735935920801784938704351036996800067770569928090615913796787641239193659500530579298396359170202670202880) * (35823446907711497500903385899308218096492777129681258434812735935920801784938704351036996800067770569928090615913796787641239193659500530579298396359170202670202880 : Int) = (9844956029926355164734981089008264633546912471751627936204512632340138945377642350965663446475854899716712675175117072489977777388041818042075362884413932272746819 : Int) * 35823446907711497500903385899308218096492777129681258434812735935920801784938704351036996800067770569928090615913796787641239193659500530579298396359170202670202880 * 1447278487987 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogP6) / ((1 : Rat) - (q11EdgeS005G028082F04LogY ^ 2))))) + ((q11EdgeS005G028082F04LogUp - q11EdgeS005G028082F04LogDown) / q11EdgeS005G028082F04LogDown)) = N3.frac (9844956029926355164734981089008264633546912471751627936204512632340138945377642350965663446475854899716712675175117072489977777388041818042075362884413932272746819) (35823446907711497500903385899308218096492777129681258434812735935920801784938704351036996800067770569928090615913796787641239193659500530579298396359170202670202880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G028082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (35823446907711497500903385899308218096492777129681258434812735935920801784938704351036996800067770569928090615913796787641239193659500530579298396359170202670202880 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (3416390124102735281076754178934881028794553482978940814477227777092056444639082369903278045660759980194863378135089567913173598638486912782602157245556850688000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((9844956029926355164734981089008264633546912471751627936204512632340138945377642350965663446475854899716712675175117072489977777388041818042075362884413932272746819 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 35823446907711497500903385899308218096492777129681258434812735935920801784938704351036996800067770569928090615913796787641239193659500530579298396359170202670202880) * (3416390124102735281076754178934881028794553482978940814477227777092056444639082369903278045660759980194863378135089567913173598638486912782602157245556850688000000000000000000000 : Int) = (10411132900047571029918588416759033826716485156988464598645887781581893540740944350329051883415373522469043982371028724863766243060499285187027411982172007569791055620487564640211 : Int) * 35823446907711497500903385899308218096492777129681258434812735935920801784938704351036996800067770569928090615913796787641239193659500530579298396359170202670202880 * 125000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogP6) / ((1 : Rat) - (q11EdgeS005G028082F04LogY ^ 2))))) + ((q11EdgeS005G028082F04LogUp - q11EdgeS005G028082F04LogDown) / q11EdgeS005G028082F04LogDown)) + ((q11EdgeS005G028082F04LogK : Rat) * L2.hi)) = N3.frac (10411132900047571029918588416759033826716485156988464598645887781581893540740944350329051883415373522469043982371028724863766243060499285187027411982172007569791055620487564640211) (3416390124102735281076754178934881028794553482978940814477227777092056444639082369903278045660759980194863378135089567913173598638486912782602157245556850688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3416390124102735281076754178934881028794553482978940814477227777092056444639082369903278045660759980194863378135089567913173598638486912782602157245556850688000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3350659984956 : Int) * 3416390124102735281076754178934881028794553482978940814477227777092056444639082369903278045660759980194863378135089567913173598638486912782602157245556850688000000000000000000000 ≤ (10411132899965293805712321131899902569283088464647071475419779953743036120574409950395406034339601365783240682662381420267852801615490962726596307528485254792885585384144497393709 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (10411132899965293805712321131899902569283088464647071475419779953743036120574409950395406034339601365783240682662381420267852801615490962726596307528485254792885585384144497393709 : Int) * 1099511627776 < ((3350659984956 : Int)+1) * 3416390124102735281076754178934881028794553482978940814477227777092056444639082369903278045660759980194863378135089567913173598638486912782602157245556850688000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogP6) / ((1 : Rat) - (q11EdgeS005G028082F04LogY ^ 2))))) + ((q11EdgeS005G028082F04LogK : Rat) * L2.lo))) = N3.frac (3350659984956) 1099511627776 := root129_rdn_cert (3350659984956 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3416390124102735281076754178934881028794553482978940814477227777092056444639082369903278045660759980194863378135089567913173598638486912782602157245556850688000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3350659984984 : Int)-1) * 3416390124102735281076754178934881028794553482978940814477227777092056444639082369903278045660759980194863378135089567913173598638486912782602157245556850688000000000000000000000 < (10411132900047571029918588416759033826716485156988464598645887781581893540740944350329051883415373522469043982371028724863766243060499285187027411982172007569791055620487564640211 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (10411132900047571029918588416759033826716485156988464598645887781581893540740944350329051883415373522469043982371028724863766243060499285187027411982172007569791055620487564640211 : Int) * 1099511627776 ≤ (3350659984984 : Int) * 3416390124102735281076754178934881028794553482978940814477227777092056444639082369903278045660759980194863378135089567913173598638486912782602157245556850688000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogP6) / ((1 : Rat) - (q11EdgeS005G028082F04LogY ^ 2))))) + ((q11EdgeS005G028082F04LogUp - q11EdgeS005G028082F04LogDown) / q11EdgeS005G028082F04LogDown)) + ((q11EdgeS005G028082F04LogK : Rat) * L2.hi))) = N3.frac (3350659984984) 1099511627776 := root129_rup_cert (3350659984984 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G028082F04LogPositive.lo = N3.frac (837664996239) (274877906944) := by simp only [q11EdgeS005G028082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G028082F04LogPositive.hi = N3.frac (418832498123) (137438953472) := by simp only [q11EdgeS005G028082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3350659984956 : Int) * 274877906944 = (837664996239 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogP6) / ((1 : Rat) - (q11EdgeS005G028082F04LogY ^ 2))))) + ((q11EdgeS005G028082F04LogK : Rat) * L2.lo))) = q11EdgeS005G028082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3350659984984 : Int) * 137438953472 = (418832498123 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G028082F04LogY * q11EdgeS005G028082F04LogP6) / ((1 : Rat) - (q11EdgeS005G028082F04LogY ^ 2))))) + ((q11EdgeS005G028082F04LogUp - q11EdgeS005G028082F04LogDown) / q11EdgeS005G028082F04LogDown)) + ((q11EdgeS005G028082F04LogK : Rat) * L2.hi))) = q11EdgeS005G028082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G028082F04LogValue : QI := ⟨((837664996239 : Rat) / 274877906944), ((418832498123 : Rat) / 137438953472)⟩
theorem q11EdgeS005G028082F04LogValue_exact : logI q11EdgeS005G028082F04LogArgument = q11EdgeS005G028082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G028082F04LogArgument q11EdgeS005G028082F04LogK q11EdgeS005G028082F04LogPositive q11EdgeS005G028082F04LogValue q11EdgeS005G028082F04LogK_exact q11EdgeS005G028082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082F04LogArgument = N3.frac (5468505841240236618825267728803601199725912921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (259654837031674863180278301880710348025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 259654837031674863180278301880710348025000000 < (5468505841240236618825267728803601199725912921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G028082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082F04LogPositive.lo = N3.frac (837664996239) (274877906944) := by simp only [q11EdgeS005G028082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G028082F04LogPositive.hi = N3.frac (418832498123) (137438953472) := by simp only [q11EdgeS005G028082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G028082F04LogValue.lo = N3.frac (837664996239) (274877906944) := by simp only [q11EdgeS005G028082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G028082F04LogValue.hi = N3.frac (418832498123) (137438953472) := by simp only [q11EdgeS005G028082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (837664996239 : Int) * 274877906944 = (837664996239 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G028082F04LogPositive.lo = q11EdgeS005G028082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (418832498123 : Int) * 137438953472 = (418832498123 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G028082F04LogPositive.hi = q11EdgeS005G028082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G028082F04AtanMagnitude : Rat := ((73287595921630755447589 : Rat) / 9870872568725000000000)
def q11EdgeS005G028082F04AtanReduced : Rat := ((9870872568725000000000 : Rat) / 73287595921630755447589)
def q11EdgeS005G028082F04AtanRatio : Rat := ((-33804105646730755447589 : Rat) / 303021256255248021790356)
def q11EdgeS005G028082F04AtanDown : Rat := ((-61329042861 : Rat) / 549755813888)
def q11EdgeS005G028082F04AtanUp : Rat := ((-122658085721 : Rat) / 1099511627776)
def q11EdgeS005G028082F04AtanIndex : Nat := 1
theorem q11EdgeS005G028082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G028082F04AtanArgument = q11EdgeS005G028082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G028082F04AtanArgument = N3.frac (73287595921630755447589) (9870872568725000000000) := by simp only [q11EdgeS005G028082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 9870872568725000000000 ≤ (73287595921630755447589 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G028082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G028082F04AtanMagnitude = N3.frac (73287595921630755447589) (9870872568725000000000) := by simp only [q11EdgeS005G028082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (73287595921630755447589 : Int) * 9870872568725000000000 = (73287595921630755447589 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G028082F04AtanArgument = q11EdgeS005G028082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G028082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G028082F04AtanMagnitude = q11EdgeS005G028082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G028082F04AtanMagnitude = N3.frac (73287595921630755447589) (9870872568725000000000) := by simp only [q11EdgeS005G028082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 9870872568725000000000 < (73287595921630755447589 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G028082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (73287595921630755447589 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (73287595921630755447589 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 9870872568725000000000 * (73287595921630755447589 : Int) = (9870872568725000000000 : Int) * 1 * (73287595921630755447589 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G028082F04AtanMagnitude) = N3.frac (9870872568725000000000) (73287595921630755447589) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G028082F04AtanReduced = N3.frac (9870872568725000000000) (73287595921630755447589) := by simp only [q11EdgeS005G028082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (73287595921630755447589 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (73287595921630755447589 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9870872568725000000000 : Int) * 73287595921630755447589 = (9870872568725000000000 : Int) * 73287595921630755447589 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G028082F04AtanMagnitude) = q11EdgeS005G028082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G028082F04AtanIndex_exact : atIdx q11EdgeS005G028082F04AtanReduced = q11EdgeS005G028082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G028082F04AtanReduced = N3.frac (9870872568725000000000) (73287595921630755447589) := by simp only [q11EdgeS005G028082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (73287595921630755447589 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 73287595921630755447589 ≤ (9870872568725000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G028082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (73287595921630755447589 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (9870872568725000000000 : Int) * 8 < (3 : Int) * 73287595921630755447589 := by decide +kernel
  have hBridge25 : q11EdgeS005G028082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G028082F04AtanIndex]
theorem q11EdgeS005G028082F04AtanRatio_exact : (q11EdgeS005G028082F04AtanReduced - (q11EdgeS005G028082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G028082F04AtanReduced * ((q11EdgeS005G028082F04AtanIndex : Rat) / 4)) = q11EdgeS005G028082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G028082F04AtanReduced = N3.frac (9870872568725000000000) (73287595921630755447589) := by simp only [q11EdgeS005G028082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G028082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G028082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G028082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G028082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (73287595921630755447589 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (293150383686523021790356 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((9870872568725000000000 : Int) * 4 - (1 : Int) * 73287595921630755447589) * (293150383686523021790356 : Int) = (-33804105646730755447589 : Int) * 73287595921630755447589 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G028082F04AtanReduced - ((q11EdgeS005G028082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-33804105646730755447589) (293150383686523021790356) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (73287595921630755447589 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (73287595921630755447589 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9870872568725000000000 : Int) * (1 : Int) * (73287595921630755447589 : Int) = (2467718142181250000000 : Int) * 73287595921630755447589 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082F04AtanReduced * ((q11EdgeS005G028082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (2467718142181250000000) (73287595921630755447589) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (73287595921630755447589 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (73287595921630755447589 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 73287595921630755447589 + (2467718142181250000000 : Int) * 1) * (73287595921630755447589 : Int) = (75755314063812005447589 : Int) * 1 * 73287595921630755447589 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G028082F04AtanReduced * ((q11EdgeS005G028082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (75755314063812005447589) (73287595921630755447589) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (293150383686523021790356 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (73287595921630755447589 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (303021256255248021790356 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (75755314063812005447589 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-33804105646730755447589 : Int) * 73287595921630755447589 * (303021256255248021790356 : Int) = (-33804105646730755447589 : Int) * 293150383686523021790356 * (75755314063812005447589 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G028082F04AtanReduced - ((q11EdgeS005G028082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G028082F04AtanReduced * ((q11EdgeS005G028082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-33804105646730755447589) (303021256255248021790356) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G028082F04AtanRatio = N3.frac (-33804105646730755447589) (303021256255248021790356) := by simp only [q11EdgeS005G028082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (303021256255248021790356 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (303021256255248021790356 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-33804105646730755447589 : Int) * 303021256255248021790356 = (-33804105646730755447589 : Int) * 303021256255248021790356 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G028082F04AtanReduced - ((q11EdgeS005G028082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G028082F04AtanReduced * ((q11EdgeS005G028082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G028082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G028082F04AtanDown_exact : rdn q11EdgeS005G028082F04AtanRatio = q11EdgeS005G028082F04AtanDown := by
  have hBridge1 : q11EdgeS005G028082F04AtanRatio = N3.frac (-33804105646730755447589) (303021256255248021790356) := by simp only [q11EdgeS005G028082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (303021256255248021790356 : Nat) := by decide +kernel
  have hInt3 : (-122658085722 : Int) * 303021256255248021790356 ≤ (-33804105646730755447589 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-33804105646730755447589 : Int) * 1099511627776 < ((-122658085722 : Int)+1) * 303021256255248021790356 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G028082F04AtanRatio) = N3.frac (-122658085722) 1099511627776 := root129_rdn_cert (-122658085722 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G028082F04AtanDown = N3.frac (-61329042861) (549755813888) := by simp only [q11EdgeS005G028082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-122658085722 : Int) * 549755813888 = (-61329042861 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G028082F04AtanRatio) = q11EdgeS005G028082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G028082F04AtanUp_exact : rup q11EdgeS005G028082F04AtanRatio = q11EdgeS005G028082F04AtanUp := by
  have hBridge1 : q11EdgeS005G028082F04AtanRatio = N3.frac (-33804105646730755447589) (303021256255248021790356) := by simp only [q11EdgeS005G028082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (303021256255248021790356 : Nat) := by decide +kernel
  have hInt3 : ((-122658085721 : Int)-1) * 303021256255248021790356 < (-33804105646730755447589 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-33804105646730755447589 : Int) * 1099511627776 ≤ (-122658085721 : Int) * 303021256255248021790356 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G028082F04AtanRatio) = N3.frac (-122658085721) 1099511627776 := root129_rup_cert (-122658085721 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G028082F04AtanUp = N3.frac (-122658085721) (1099511627776) := by simp only [q11EdgeS005G028082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-122658085721 : Int) * 1099511627776 = (-122658085721 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G028082F04AtanRatio) = q11EdgeS005G028082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G028082F04AtanH0 : Rat := ((966867787619836529343117897581410189583517519967001216482841840563073862123035180336961166661531941159526145775761242053 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G028082F04AtanH1 : Rat := ((3188549126151716947239911667867105166683735244234733271873787487450606669237929193897389450786441 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G028082F04AtanH2 : Rat := ((2107022720123786289555411349954052101499620832687600896614308712077521013 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G028082F04AtanH3 : Rat := ((995155718591697810398876678171290862298693025911 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G028082F04AtanH4 : Rat := ((3290694740456012854854095 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G028082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G028082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G028082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G028082F04AtanP1 : Rat := ((3761251498246375065321 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G028082F04AtanP2 : Rat := ((14147012833060601171077618874527927016833041 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G028082F04AtanP3 : Rat := ((53210473214059881290338579147967016981070907198956379142926071161 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G028082F04AtanP4 : Rat := ((200137972098781336978863477815995179478431089679358526069662248311933901955365269307681 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G028082F04AtanP5 : Rat := ((752769247412532513635242777635564839317284841508879174288938349623100677830863185398776112008232662822030601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G028082F04AtanP6 : Rat := ((2831354459664184113387165031256368412465922672637491296466385691116468889512282911945336672550018489401374240205633855519235887921 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G028082F04AtanH6_exact : hsum (-q11EdgeS005G028082F04AtanDown ^ 2) 6 0 = q11EdgeS005G028082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G028082F04AtanDown = N3.frac (-61329042861) (549755813888) := by simp only [q11EdgeS005G028082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61329042861 : Int) * (-61329042861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3761251498246375065321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082F04AtanDown * q11EdgeS005G028082F04AtanDown) = N3.frac (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F04AtanDown ^ 2) = (q11EdgeS005G028082F04AtanDown * q11EdgeS005G028082F04AtanDown) := pow_two q11EdgeS005G028082F04AtanDown
  have hBridge8 : (q11EdgeS005G028082F04AtanDown ^ 2) = N3.frac (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F04AtanDown ^ 2)) = N3.frac (-3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G028082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G028082F04AtanH5_exact : hsum (-q11EdgeS005G028082F04AtanDown ^ 2) 5 1 = q11EdgeS005G028082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G028082F04AtanDown = N3.frac (-61329042861) (549755813888) := by simp only [q11EdgeS005G028082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61329042861 : Int) * (-61329042861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3761251498246375065321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082F04AtanDown * q11EdgeS005G028082F04AtanDown) = N3.frac (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F04AtanDown ^ 2) = (q11EdgeS005G028082F04AtanDown * q11EdgeS005G028082F04AtanDown) := pow_two q11EdgeS005G028082F04AtanDown
  have hBridge8 : (q11EdgeS005G028082F04AtanDown ^ 2) = N3.frac (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F04AtanDown ^ 2)) = N3.frac (-3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3761251498246375065321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G028082F04AtanDown ^ 2)) * q11EdgeS005G028082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G028082F04AtanDown ^ 2)) * q11EdgeS005G028082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G028082F04AtanDown ^ 2)) * q11EdgeS005G028082F04AtanH6)) = q11EdgeS005G028082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082F04AtanDown ^ 2) 5 0 q11EdgeS005G028082F04AtanH6 q11EdgeS005G028082F04AtanH5 q11EdgeS005G028082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fcacd0872a5699dd : q11EdgeS005G028082F04AtanH4 = N3.frac (3290694740456012854854095) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G028082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F04AtanH4_exact : hsum (-q11EdgeS005G028082F04AtanDown ^ 2) 4 2 = q11EdgeS005G028082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G028082F04AtanDown = N3.frac (-61329042861) (549755813888) := by simp only [q11EdgeS005G028082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61329042861 : Int) * (-61329042861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3761251498246375065321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082F04AtanDown * q11EdgeS005G028082F04AtanDown) = N3.frac (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F04AtanDown ^ 2) = (q11EdgeS005G028082F04AtanDown * q11EdgeS005G028082F04AtanDown) := pow_two q11EdgeS005G028082F04AtanDown
  have hBridge8 : (q11EdgeS005G028082F04AtanDown ^ 2) = N3.frac (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F04AtanDown ^ 2)) = N3.frac (-3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F04AtanH4 = N3.frac (3290694740456012854854095) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fcacd0872a5699dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3761251498246375065321 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3761251498246375065321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G028082F04AtanDown ^ 2)) * q11EdgeS005G028082F04AtanH5) = N3.frac (-3761251498246375065321) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3761251498246375065321 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3290694740456012854854095 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G028082F04AtanDown ^ 2)) * q11EdgeS005G028082F04AtanH5)) = N3.frac (3290694740456012854854095) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3290694740456012854854095 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3290694740456012854854095 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G028082F04AtanDown ^ 2)) * q11EdgeS005G028082F04AtanH5)) = q11EdgeS005G028082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082F04AtanDown ^ 2) 4 1 q11EdgeS005G028082F04AtanH5 q11EdgeS005G028082F04AtanH4 q11EdgeS005G028082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2fc55f5385db6186 : q11EdgeS005G028082F04AtanH3 = N3.frac (995155718591697810398876678171290862298693025911) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G028082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F04AtanH3_exact : hsum (-q11EdgeS005G028082F04AtanDown ^ 2) 3 3 = q11EdgeS005G028082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G028082F04AtanDown = N3.frac (-61329042861) (549755813888) := by simp only [q11EdgeS005G028082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61329042861 : Int) * (-61329042861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3761251498246375065321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082F04AtanDown * q11EdgeS005G028082F04AtanDown) = N3.frac (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F04AtanDown ^ 2) = (q11EdgeS005G028082F04AtanDown * q11EdgeS005G028082F04AtanDown) := pow_two q11EdgeS005G028082F04AtanDown
  have hBridge8 : (q11EdgeS005G028082F04AtanDown ^ 2) = N3.frac (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F04AtanDown ^ 2)) = N3.frac (-3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F04AtanH3 = N3.frac (995155718591697810398876678171290862298693025911) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2fc55f5385db6186
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082F04AtanH4 = N3.frac (3290694740456012854854095) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fcacd0872a5699dd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3761251498246375065321 : Int) * (3290694740456012854854095 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1375236724756849409450949188736244816394371055 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082F04AtanDown ^ 2)) * q11EdgeS005G028082F04AtanH4) = N3.frac (-1375236724756849409450949188736244816394371055) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1375236724756849409450949188736244816394371055 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (995155718591697810398876678171290862298693025911 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G028082F04AtanDown ^ 2)) * q11EdgeS005G028082F04AtanH4)) = N3.frac (995155718591697810398876678171290862298693025911) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (995155718591697810398876678171290862298693025911 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (995155718591697810398876678171290862298693025911 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G028082F04AtanDown ^ 2)) * q11EdgeS005G028082F04AtanH4)) = q11EdgeS005G028082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082F04AtanDown ^ 2) 3 2 q11EdgeS005G028082F04AtanH4 q11EdgeS005G028082F04AtanH3 q11EdgeS005G028082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_622ccff7e6209f48 : q11EdgeS005G028082F04AtanH2 = N3.frac (2107022720123786289555411349954052101499620832687600896614308712077521013) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G028082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F04AtanH2_exact : hsum (-q11EdgeS005G028082F04AtanDown ^ 2) 2 4 = q11EdgeS005G028082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G028082F04AtanDown = N3.frac (-61329042861) (549755813888) := by simp only [q11EdgeS005G028082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61329042861 : Int) * (-61329042861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3761251498246375065321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082F04AtanDown * q11EdgeS005G028082F04AtanDown) = N3.frac (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F04AtanDown ^ 2) = (q11EdgeS005G028082F04AtanDown * q11EdgeS005G028082F04AtanDown) := pow_two q11EdgeS005G028082F04AtanDown
  have hBridge8 : (q11EdgeS005G028082F04AtanDown ^ 2) = N3.frac (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F04AtanDown ^ 2)) = N3.frac (-3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F04AtanH2 = N3.frac (2107022720123786289555411349954052101499620832687600896614308712077521013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_622ccff7e6209f48
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082F04AtanH3 = N3.frac (995155718591697810398876678171290862298693025911) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2fc55f5385db6186
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3761251498246375065321 : Int) * (995155718591697810398876678171290862298693025911 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-3743030937541471394898691125454347571064146148175632475149749770532431 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082F04AtanDown ^ 2)) * q11EdgeS005G028082F04AtanH3) = N3.frac (-3743030937541471394898691125454347571064146148175632475149749770532431) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-3743030937541471394898691125454347571064146148175632475149749770532431 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2107022720123786289555411349954052101499620832687600896614308712077521013 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G028082F04AtanDown ^ 2)) * q11EdgeS005G028082F04AtanH3)) = N3.frac (2107022720123786289555411349954052101499620832687600896614308712077521013) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2107022720123786289555411349954052101499620832687600896614308712077521013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2107022720123786289555411349954052101499620832687600896614308712077521013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G028082F04AtanDown ^ 2)) * q11EdgeS005G028082F04AtanH3)) = q11EdgeS005G028082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082F04AtanDown ^ 2) 2 3 q11EdgeS005G028082F04AtanH3 q11EdgeS005G028082F04AtanH2 q11EdgeS005G028082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_64b2060527de49fe : q11EdgeS005G028082F04AtanH1 = N3.frac (3188549126151716947239911667867105166683735244234733271873787487450606669237929193897389450786441) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G028082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F04AtanH1_exact : hsum (-q11EdgeS005G028082F04AtanDown ^ 2) 1 5 = q11EdgeS005G028082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G028082F04AtanDown = N3.frac (-61329042861) (549755813888) := by simp only [q11EdgeS005G028082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61329042861 : Int) * (-61329042861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3761251498246375065321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082F04AtanDown * q11EdgeS005G028082F04AtanDown) = N3.frac (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F04AtanDown ^ 2) = (q11EdgeS005G028082F04AtanDown * q11EdgeS005G028082F04AtanDown) := pow_two q11EdgeS005G028082F04AtanDown
  have hBridge8 : (q11EdgeS005G028082F04AtanDown ^ 2) = N3.frac (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F04AtanDown ^ 2)) = N3.frac (-3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F04AtanH1 = N3.frac (3188549126151716947239911667867105166683735244234733271873787487450606669237929193897389450786441) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_64b2060527de49fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082F04AtanH2 = N3.frac (2107022720123786289555411349954052101499620832687600896614308712077521013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_622ccff7e6209f48
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3761251498246375065321 : Int) * (2107022720123786289555411349954052101499620832687600896614308712077521013 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-7925042362904743787325481642315939389329451280233852643126851854426155078954086095193625090173 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082F04AtanDown ^ 2)) * q11EdgeS005G028082F04AtanH2) = N3.frac (-7925042362904743787325481642315939389329451280233852643126851854426155078954086095193625090173) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-7925042362904743787325481642315939389329451280233852643126851854426155078954086095193625090173 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3188549126151716947239911667867105166683735244234733271873787487450606669237929193897389450786441 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G028082F04AtanDown ^ 2)) * q11EdgeS005G028082F04AtanH2)) = N3.frac (3188549126151716947239911667867105166683735244234733271873787487450606669237929193897389450786441) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3188549126151716947239911667867105166683735244234733271873787487450606669237929193897389450786441 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3188549126151716947239911667867105166683735244234733271873787487450606669237929193897389450786441 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G028082F04AtanDown ^ 2)) * q11EdgeS005G028082F04AtanH2)) = q11EdgeS005G028082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082F04AtanDown ^ 2) 1 4 q11EdgeS005G028082F04AtanH2 q11EdgeS005G028082F04AtanH1 q11EdgeS005G028082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a0dcfb8299d365dd : q11EdgeS005G028082F04AtanH0 = N3.frac (966867787619836529343117897581410189583517519967001216482841840563073862123035180336961166661531941159526145775761242053) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G028082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F04AtanH0_exact : hsum (-q11EdgeS005G028082F04AtanDown ^ 2) 0 6 = q11EdgeS005G028082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G028082F04AtanDown = N3.frac (-61329042861) (549755813888) := by simp only [q11EdgeS005G028082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61329042861 : Int) * (-61329042861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3761251498246375065321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082F04AtanDown * q11EdgeS005G028082F04AtanDown) = N3.frac (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F04AtanDown ^ 2) = (q11EdgeS005G028082F04AtanDown * q11EdgeS005G028082F04AtanDown) := pow_two q11EdgeS005G028082F04AtanDown
  have hBridge8 : (q11EdgeS005G028082F04AtanDown ^ 2) = N3.frac (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F04AtanDown ^ 2)) = N3.frac (-3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F04AtanH0 = N3.frac (966867787619836529343117897581410189583517519967001216482841840563073862123035180336961166661531941159526145775761242053) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a0dcfb8299d365dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082F04AtanH1 = N3.frac (3188549126151716947239911667867105166683735244234733271873787487450606669237929193897389450786441) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_64b2060527de49fe
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3761251498246375065321 : Int) * (3188549126151716947239911667867105166683735244234733271873787487450606669237929193897389450786441 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-3997645059323438447437650486128454573647255657267389415404108917540722326656089128286353858832380229949167905398704187 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082F04AtanDown ^ 2)) * q11EdgeS005G028082F04AtanH1) = N3.frac (-3997645059323438447437650486128454573647255657267389415404108917540722326656089128286353858832380229949167905398704187) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-3997645059323438447437650486128454573647255657267389415404108917540722326656089128286353858832380229949167905398704187 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (966867787619836529343117897581410189583517519967001216482841840563073862123035180336961166661531941159526145775761242053 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G028082F04AtanDown ^ 2)) * q11EdgeS005G028082F04AtanH1)) = N3.frac (966867787619836529343117897581410189583517519967001216482841840563073862123035180336961166661531941159526145775761242053) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (966867787619836529343117897581410189583517519967001216482841840563073862123035180336961166661531941159526145775761242053 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (966867787619836529343117897581410189583517519967001216482841840563073862123035180336961166661531941159526145775761242053 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G028082F04AtanDown ^ 2)) * q11EdgeS005G028082F04AtanH1)) = q11EdgeS005G028082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082F04AtanDown ^ 2) 0 5 q11EdgeS005G028082F04AtanH1 q11EdgeS005G028082F04AtanH0 q11EdgeS005G028082F04AtanH1_exact hBridge33
theorem q11EdgeS005G028082F04AtanP0_exact : (q11EdgeS005G028082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G028082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G028082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G028082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6071a628ff257748 : q11EdgeS005G028082F04AtanP1 = N3.frac (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G028082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F04AtanP1_exact : (q11EdgeS005G028082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G028082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G028082F04AtanP1 = N3.frac (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6071a628ff257748
  have hBridge2 : q11EdgeS005G028082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F04AtanDown = N3.frac (-61329042861) (549755813888) := by simp only [q11EdgeS005G028082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61329042861 : Int) * (-61329042861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3761251498246375065321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082F04AtanDown * q11EdgeS005G028082F04AtanDown) = N3.frac (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F04AtanDown ^ 2) = (q11EdgeS005G028082F04AtanDown * q11EdgeS005G028082F04AtanDown) := pow_two q11EdgeS005G028082F04AtanDown
  have hBridge10 : (q11EdgeS005G028082F04AtanDown ^ 2) = N3.frac (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3761251498246375065321 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3761251498246375065321 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082F04AtanP0 * (q11EdgeS005G028082F04AtanDown ^ 2)) = N3.frac (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3761251498246375065321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3761251498246375065321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082F04AtanP0 * (q11EdgeS005G028082F04AtanDown ^ 2)) = q11EdgeS005G028082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F04AtanDown ^ 2) 0 q11EdgeS005G028082F04AtanP0 q11EdgeS005G028082F04AtanP1 q11EdgeS005G028082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9ee45072e19997a3 : q11EdgeS005G028082F04AtanP2 = N3.frac (14147012833060601171077618874527927016833041) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G028082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F04AtanP2_exact : (q11EdgeS005G028082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G028082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G028082F04AtanP2 = N3.frac (14147012833060601171077618874527927016833041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9ee45072e19997a3
  have hBridge2 : q11EdgeS005G028082F04AtanP1 = N3.frac (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6071a628ff257748
  have hBridge3 : q11EdgeS005G028082F04AtanDown = N3.frac (-61329042861) (549755813888) := by simp only [q11EdgeS005G028082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61329042861 : Int) * (-61329042861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3761251498246375065321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082F04AtanDown * q11EdgeS005G028082F04AtanDown) = N3.frac (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F04AtanDown ^ 2) = (q11EdgeS005G028082F04AtanDown * q11EdgeS005G028082F04AtanDown) := pow_two q11EdgeS005G028082F04AtanDown
  have hBridge10 : (q11EdgeS005G028082F04AtanDown ^ 2) = N3.frac (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3761251498246375065321 : Int) * (3761251498246375065321 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (14147012833060601171077618874527927016833041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082F04AtanP1 * (q11EdgeS005G028082F04AtanDown ^ 2)) = N3.frac (14147012833060601171077618874527927016833041) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14147012833060601171077618874527927016833041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (14147012833060601171077618874527927016833041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082F04AtanP1 * (q11EdgeS005G028082F04AtanDown ^ 2)) = q11EdgeS005G028082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F04AtanDown ^ 2) 1 q11EdgeS005G028082F04AtanP1 q11EdgeS005G028082F04AtanP2 q11EdgeS005G028082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b5d98f1e8db9236c : q11EdgeS005G028082F04AtanP3 = N3.frac (53210473214059881290338579147967016981070907198956379142926071161) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G028082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F04AtanP3_exact : (q11EdgeS005G028082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G028082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G028082F04AtanP3 = N3.frac (53210473214059881290338579147967016981070907198956379142926071161) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b5d98f1e8db9236c
  have hBridge2 : q11EdgeS005G028082F04AtanP2 = N3.frac (14147012833060601171077618874527927016833041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9ee45072e19997a3
  have hBridge3 : q11EdgeS005G028082F04AtanDown = N3.frac (-61329042861) (549755813888) := by simp only [q11EdgeS005G028082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61329042861 : Int) * (-61329042861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3761251498246375065321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082F04AtanDown * q11EdgeS005G028082F04AtanDown) = N3.frac (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F04AtanDown ^ 2) = (q11EdgeS005G028082F04AtanDown * q11EdgeS005G028082F04AtanDown) := pow_two q11EdgeS005G028082F04AtanDown
  have hBridge10 : (q11EdgeS005G028082F04AtanDown ^ 2) = N3.frac (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14147012833060601171077618874527927016833041 : Int) * (3761251498246375065321 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (53210473214059881290338579147967016981070907198956379142926071161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082F04AtanP2 * (q11EdgeS005G028082F04AtanDown ^ 2)) = N3.frac (53210473214059881290338579147967016981070907198956379142926071161) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53210473214059881290338579147967016981070907198956379142926071161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (53210473214059881290338579147967016981070907198956379142926071161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082F04AtanP2 * (q11EdgeS005G028082F04AtanDown ^ 2)) = q11EdgeS005G028082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F04AtanDown ^ 2) 2 q11EdgeS005G028082F04AtanP2 q11EdgeS005G028082F04AtanP3 q11EdgeS005G028082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a7648651808b6d32 : q11EdgeS005G028082F04AtanP4 = N3.frac (200137972098781336978863477815995179478431089679358526069662248311933901955365269307681) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G028082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F04AtanP4_exact : (q11EdgeS005G028082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G028082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G028082F04AtanP4 = N3.frac (200137972098781336978863477815995179478431089679358526069662248311933901955365269307681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a7648651808b6d32
  have hBridge2 : q11EdgeS005G028082F04AtanP3 = N3.frac (53210473214059881290338579147967016981070907198956379142926071161) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b5d98f1e8db9236c
  have hBridge3 : q11EdgeS005G028082F04AtanDown = N3.frac (-61329042861) (549755813888) := by simp only [q11EdgeS005G028082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61329042861 : Int) * (-61329042861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3761251498246375065321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082F04AtanDown * q11EdgeS005G028082F04AtanDown) = N3.frac (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F04AtanDown ^ 2) = (q11EdgeS005G028082F04AtanDown * q11EdgeS005G028082F04AtanDown) := pow_two q11EdgeS005G028082F04AtanDown
  have hBridge10 : (q11EdgeS005G028082F04AtanDown ^ 2) = N3.frac (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53210473214059881290338579147967016981070907198956379142926071161 : Int) * (3761251498246375065321 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (200137972098781336978863477815995179478431089679358526069662248311933901955365269307681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082F04AtanP3 * (q11EdgeS005G028082F04AtanDown ^ 2)) = N3.frac (200137972098781336978863477815995179478431089679358526069662248311933901955365269307681) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (200137972098781336978863477815995179478431089679358526069662248311933901955365269307681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (200137972098781336978863477815995179478431089679358526069662248311933901955365269307681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082F04AtanP3 * (q11EdgeS005G028082F04AtanDown ^ 2)) = q11EdgeS005G028082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F04AtanDown ^ 2) 3 q11EdgeS005G028082F04AtanP3 q11EdgeS005G028082F04AtanP4 q11EdgeS005G028082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_68585129b8da3f1a : q11EdgeS005G028082F04AtanP5 = N3.frac (752769247412532513635242777635564839317284841508879174288938349623100677830863185398776112008232662822030601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G028082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F04AtanP5_exact : (q11EdgeS005G028082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G028082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G028082F04AtanP5 = N3.frac (752769247412532513635242777635564839317284841508879174288938349623100677830863185398776112008232662822030601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_68585129b8da3f1a
  have hBridge2 : q11EdgeS005G028082F04AtanP4 = N3.frac (200137972098781336978863477815995179478431089679358526069662248311933901955365269307681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a7648651808b6d32
  have hBridge3 : q11EdgeS005G028082F04AtanDown = N3.frac (-61329042861) (549755813888) := by simp only [q11EdgeS005G028082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61329042861 : Int) * (-61329042861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3761251498246375065321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082F04AtanDown * q11EdgeS005G028082F04AtanDown) = N3.frac (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F04AtanDown ^ 2) = (q11EdgeS005G028082F04AtanDown * q11EdgeS005G028082F04AtanDown) := pow_two q11EdgeS005G028082F04AtanDown
  have hBridge10 : (q11EdgeS005G028082F04AtanDown ^ 2) = N3.frac (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (200137972098781336978863477815995179478431089679358526069662248311933901955365269307681 : Int) * (3761251498246375065321 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (752769247412532513635242777635564839317284841508879174288938349623100677830863185398776112008232662822030601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082F04AtanP4 * (q11EdgeS005G028082F04AtanDown ^ 2)) = N3.frac (752769247412532513635242777635564839317284841508879174288938349623100677830863185398776112008232662822030601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (752769247412532513635242777635564839317284841508879174288938349623100677830863185398776112008232662822030601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (752769247412532513635242777635564839317284841508879174288938349623100677830863185398776112008232662822030601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082F04AtanP4 * (q11EdgeS005G028082F04AtanDown ^ 2)) = q11EdgeS005G028082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F04AtanDown ^ 2) 4 q11EdgeS005G028082F04AtanP4 q11EdgeS005G028082F04AtanP5 q11EdgeS005G028082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_385e9f46a92884c4 : q11EdgeS005G028082F04AtanP6 = N3.frac (2831354459664184113387165031256368412465922672637491296466385691116468889512282911945336672550018489401374240205633855519235887921) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G028082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F04AtanP6_exact : (q11EdgeS005G028082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G028082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G028082F04AtanP6 = N3.frac (2831354459664184113387165031256368412465922672637491296466385691116468889512282911945336672550018489401374240205633855519235887921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_385e9f46a92884c4
  have hBridge2 : q11EdgeS005G028082F04AtanP5 = N3.frac (752769247412532513635242777635564839317284841508879174288938349623100677830863185398776112008232662822030601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_68585129b8da3f1a
  have hBridge3 : q11EdgeS005G028082F04AtanDown = N3.frac (-61329042861) (549755813888) := by simp only [q11EdgeS005G028082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61329042861 : Int) * (-61329042861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3761251498246375065321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082F04AtanDown * q11EdgeS005G028082F04AtanDown) = N3.frac (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F04AtanDown ^ 2) = (q11EdgeS005G028082F04AtanDown * q11EdgeS005G028082F04AtanDown) := pow_two q11EdgeS005G028082F04AtanDown
  have hBridge10 : (q11EdgeS005G028082F04AtanDown ^ 2) = N3.frac (3761251498246375065321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (752769247412532513635242777635564839317284841508879174288938349623100677830863185398776112008232662822030601 : Int) * (3761251498246375065321 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2831354459664184113387165031256368412465922672637491296466385691116468889512282911945336672550018489401374240205633855519235887921 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082F04AtanP5 * (q11EdgeS005G028082F04AtanDown ^ 2)) = N3.frac (2831354459664184113387165031256368412465922672637491296466385691116468889512282911945336672550018489401374240205633855519235887921) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2831354459664184113387165031256368412465922672637491296466385691116468889512282911945336672550018489401374240205633855519235887921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2831354459664184113387165031256368412465922672637491296466385691116468889512282911945336672550018489401374240205633855519235887921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082F04AtanP5 * (q11EdgeS005G028082F04AtanDown ^ 2)) = q11EdgeS005G028082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F04AtanDown ^ 2) 5 q11EdgeS005G028082F04AtanP5 q11EdgeS005G028082F04AtanP6 q11EdgeS005G028082F04AtanP5_exact hBridge19
def q11EdgeS005G028082F04AtanSeries : QI := ⟨((-232978740115523292226238933967476657944159699623948452566729145627305632994909450670059743548704612758254335209392766746786682974655597196858817902703919261 : Rat) / (5005 * 2 ^ 507)), ((-232978740113482316677277241017357359041178133375059463542875508199065272919561511468422064369216935129909744451028671533484911111066345003450596154365329251 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G028082F04AtanShifted : QI := ⟨((26775115017025103443901677043360078332960033399118909333035102675266094141307529229562208065402242365703442732402755917971145138567631860121521124467439209867309858743283 : Rat) / (477313995361328125 * 2 ^ 507)), ((26775115017219746040447451776732239011651140762213263511044686773032438033292191358559237702752807231008907196805853994960896949998392468908191011514796964232407741570061 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G028082F04AtanPositive : QI := ⟨((287371111361638990531451536773959471829948154131611695227667638621290168767173054580685092100034293347966201662757040623233401219757088425827917006858344096741508812956659 : Rat) / (477313995361328125 * 2 ^ 507)), ((287371111361833633128997270002968851140195414719353396436734613676114956218200921866989320812763605536708602578093436448425068793764658004060456789475291474655917564959757 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G028082F04AtanValue : QI := ⟨((789952482547 : Rat) / 549755813888), ((197488120637 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_a4993e47757cad0b : q11EdgeS005G028082F04AtanSeries.lo = N3.frac (-232978740115523292226238933967476657944159699623948452566729145627305632994909450670059743548704612758254335209392766746786682974655597196858817902703919261) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_515fac8138c518c6 : q11EdgeS005G028082F04AtanSeries.hi = N3.frac (-232978740113482316677277241017357359041178133375059463542875508199065272919561511468422064369216935129909744451028671533484911111066345003450596154365329251) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F04AtanSeries_exact : atser q11EdgeS005G028082F04AtanRatio = q11EdgeS005G028082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G028082F04AtanRatio q11EdgeS005G028082F04AtanDown q11EdgeS005G028082F04AtanUp q11EdgeS005G028082F04AtanH0 q11EdgeS005G028082F04AtanP6 q11EdgeS005G028082F04AtanSeries
    q11EdgeS005G028082F04AtanDown_exact q11EdgeS005G028082F04AtanUp_exact q11EdgeS005G028082F04AtanH0_exact q11EdgeS005G028082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082F04AtanDown = N3.frac (-61329042861) (549755813888) := by simp only [q11EdgeS005G028082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082F04AtanUp = N3.frac (-122658085721) (1099511627776) := by simp only [q11EdgeS005G028082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G028082F04AtanH0 = N3.frac (966867787619836529343117897581410189583517519967001216482841840563073862123035180336961166661531941159526145775761242053) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a0dcfb8299d365dd
  have hBridge7 : q11EdgeS005G028082F04AtanP6 = N3.frac (2831354459664184113387165031256368412465922672637491296466385691116468889512282911945336672550018489401374240205633855519235887921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_385e9f46a92884c4
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-61329042861 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G028082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-61329042861 : Int) * (966867787619836529343117897581410189583517519967001216482841840563073862123035180336961166661531941159526145775761242053 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-59297075987857199681897561716146513753789681721200640911315346910976885264052429030296355812677656699293109032731795308771032633633 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G028082F04AtanDown * q11EdgeS005G028082F04AtanH0) = N3.frac (-59297075987857199681897561716146513753789681721200640911315346910976885264052429030296355812677656699293109032731795308771032633633) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G028082F04AtanDown) = N3.frac (61329042861) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-61329042861) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (61329042861 : Int) * (2831354459664184113387165031256368412465922672637491296466385691116468889512282911945336672550018489401374240205633855519235887921 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (173644259011428243156516728089202223047329098292096375636501425896239027467871872092653441679895206102839355009872628178811899180276401181981 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G028082F04AtanDown) * q11EdgeS005G028082F04AtanP6) = N3.frac (173644259011428243156516728089202223047329098292096375636501425896239027467871872092653441679895206102839355009872628178811899180276401181981) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (173644259011428243156516728089202223047329098292096375636501425896239027467871872092653441679895206102839355009872628178811899180276401181981 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (173644259011428243156516728089202223047329098292096375636501425896239027467871872092653441679895206102839355009872628178811899180276401181981 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G028082F04AtanDown) * q11EdgeS005G028082F04AtanP6) / (13 : Rat)) = N3.frac (173644259011428243156516728089202223047329098292096375636501425896239027467871872092653441679895206102839355009872628178811899180276401181981) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-59297075987857199681897561716146513753789681721200640911315346910976885264052429030296355812677656699293109032731795308771032633633 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (173644259011428243156516728089202223047329098292096375636501425896239027467871872092653441679895206102839355009872628178811899180276401181981 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-232978740115523292226238933967476657944159699623948452566729145627305632994909450670059743548704612758254335209392766746786682974655597196858817902703919261 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G028082F04AtanDown * q11EdgeS005G028082F04AtanH0) - (((-q11EdgeS005G028082F04AtanDown) * q11EdgeS005G028082F04AtanP6) / (13 : Rat))) = N3.frac (-232978740115523292226238933967476657944159699623948452566729145627305632994909450670059743548704612758254335209392766746786682974655597196858817902703919261) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-59297075987857199681897561716146513753789681721200640911315346910976885264052429030296355812677656699293109032731795308771032633633 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (173644259011428243156516728089202223047329098292096375636501425896239027467871872092653441679895206102839355009872628178811899180276401181981 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-232978740115389586146800134220246140063531013912202009161044231418065526896969346618909482207193269608160815900693580443429081050957912034490005073793793891 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G028082F04AtanDown * q11EdgeS005G028082F04AtanH0) + (((-q11EdgeS005G028082F04AtanDown) * q11EdgeS005G028082F04AtanP6) / (13 : Rat))) = N3.frac (-232978740115389586146800134220246140063531013912202009161044231418065526896969346618909482207193269608160815900693580443429081050957912034490005073793793891) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-122658085721 : Int) * 549755813888 - (-61329042861 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G028082F04AtanUp - q11EdgeS005G028082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-232978740115389586146800134220246140063531013912202009161044231418065526896969346618909482207193269608160815900693580443429081050957912034490005073793793891 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-232978740113482316677277241017357359041178133375059463542875508199065272919561511468422064369216935129909744451028671533484911111066345003450596154365329251 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G028082F04AtanDown * q11EdgeS005G028082F04AtanH0) + (((-q11EdgeS005G028082F04AtanDown) * q11EdgeS005G028082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G028082F04AtanUp - q11EdgeS005G028082F04AtanDown)) = N3.frac (-232978740113482316677277241017357359041178133375059463542875508199065272919561511468422064369216935129909744451028671533484911111066345003450596154365329251) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G028082F04AtanSeries.lo = N3.frac (-232978740115523292226238933967476657944159699623948452566729145627305632994909450670059743548704612758254335209392766746786682974655597196858817902703919261) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a4993e47757cad0b
  have hBridge53 : q11EdgeS005G028082F04AtanSeries.hi = N3.frac (-232978740113482316677277241017357359041178133375059463542875508199065272919561511468422064369216935129909744451028671533484911111066345003450596154365329251) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_515fac8138c518c6
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-232978740115523292226238933967476657944159699623948452566729145627305632994909450670059743548704612758254335209392766746786682974655597196858817902703919261 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-232978740115523292226238933967476657944159699623948452566729145627305632994909450670059743548704612758254335209392766746786682974655597196858817902703919261 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G028082F04AtanDown * q11EdgeS005G028082F04AtanH0) - (((-q11EdgeS005G028082F04AtanDown) * q11EdgeS005G028082F04AtanP6) / (13 : Rat))) = q11EdgeS005G028082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-232978740113482316677277241017357359041178133375059463542875508199065272919561511468422064369216935129909744451028671533484911111066345003450596154365329251 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-232978740113482316677277241017357359041178133375059463542875508199065272919561511468422064369216935129909744451028671533484911111066345003450596154365329251 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G028082F04AtanDown * q11EdgeS005G028082F04AtanH0) + (((-q11EdgeS005G028082F04AtanDown) * q11EdgeS005G028082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G028082F04AtanUp - q11EdgeS005G028082F04AtanDown)) = q11EdgeS005G028082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_8909597eb5dd3b5f : q11EdgeS005G028082F04AtanShifted.lo = N3.frac (26775115017025103443901677043360078332960033399118909333035102675266094141307529229562208065402242365703442732402755917971145138567631860121521124467439209867309858743283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bf1a62446e5f3da8 : q11EdgeS005G028082F04AtanShifted.hi = N3.frac (26775115017219746040447451776732239011651140762213263511044686773032438033292191358559237702752807231008907196805853994960896949998392468908191011514796964232407741570061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F04AtanShifted_exact : atanS q11EdgeS005G028082F04AtanReduced = q11EdgeS005G028082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G028082F04AtanReduced q11EdgeS005G028082F04AtanRatio q11EdgeS005G028082F04AtanIndex q11EdgeS005G028082F04AtanSeries q11EdgeS005G028082F04AtanShifted
    q11EdgeS005G028082F04AtanIndex_exact q11EdgeS005G028082F04AtanRatio_exact q11EdgeS005G028082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G028082F04AtanSeries.lo = N3.frac (-232978740115523292226238933967476657944159699623948452566729145627305632994909450670059743548704612758254335209392766746786682974655597196858817902703919261) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a4993e47757cad0b
  have hBridge9 : q11EdgeS005G028082F04AtanSeries.hi = N3.frac (-232978740113482316677277241017357359041178133375059463542875508199065272919561511468422064369216935129909744451028671533484911111066345003450596154365329251) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_515fac8138c518c6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-232978740115523292226238933967476657944159699623948452566729145627305632994909450670059743548704612758254335209392766746786682974655597196858817902703919261 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (26775115017025103443901677043360078332960033399118909333035102675266094141307529229562208065402242365703442732402755917971145138567631860121521124467439209867309858743283 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G028082F04AtanSeries.lo) = N3.frac (26775115017025103443901677043360078332960033399118909333035102675266094141307529229562208065402242365703442732402755917971145138567631860121521124467439209867309858743283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-232978740113482316677277241017357359041178133375059463542875508199065272919561511468422064369216935129909744451028671533484911111066345003450596154365329251 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (26775115017219746040447451776732239011651140762213263511044686773032438033292191358559237702752807231008907196805853994960896949998392468908191011514796964232407741570061 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G028082F04AtanSeries.hi) = N3.frac (26775115017219746040447451776732239011651140762213263511044686773032438033292191358559237702752807231008907196805853994960896949998392468908191011514796964232407741570061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G028082F04AtanShifted.lo = N3.frac (26775115017025103443901677043360078332960033399118909333035102675266094141307529229562208065402242365703442732402755917971145138567631860121521124467439209867309858743283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8909597eb5dd3b5f
  have hBridge21 : q11EdgeS005G028082F04AtanShifted.hi = N3.frac (26775115017219746040447451776732239011651140762213263511044686773032438033292191358559237702752807231008907196805853994960896949998392468908191011514796964232407741570061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bf1a62446e5f3da8
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (26775115017025103443901677043360078332960033399118909333035102675266094141307529229562208065402242365703442732402755917971145138567631860121521124467439209867309858743283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (26775115017025103443901677043360078332960033399118909333035102675266094141307529229562208065402242365703442732402755917971145138567631860121521124467439209867309858743283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G028082F04AtanSeries.lo) = q11EdgeS005G028082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (26775115017219746040447451776732239011651140762213263511044686773032438033292191358559237702752807231008907196805853994960896949998392468908191011514796964232407741570061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (26775115017219746040447451776732239011651140762213263511044686773032438033292191358559237702752807231008907196805853994960896949998392468908191011514796964232407741570061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G028082F04AtanSeries.hi) = q11EdgeS005G028082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G028082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b57521af0cf4f3a7 : q11EdgeS005G028082F04AtanPositive.lo = N3.frac (287371111361638990531451536773959471829948154131611695227667638621290168767173054580685092100034293347966201662757040623233401219757088425827917006858344096741508812956659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_993fd58de4a8a8f5 : q11EdgeS005G028082F04AtanPositive.hi = N3.frac (287371111361833633128997270002968851140195414719353396436734613676114956218200921866989320812763605536708602578093436448425068793764658004060456789475291474655917564959757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F04AtanPositive_exact : atanP q11EdgeS005G028082F04AtanMagnitude = q11EdgeS005G028082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G028082F04AtanMagnitude q11EdgeS005G028082F04AtanReduced q11EdgeS005G028082F04AtanShifted q11EdgeS005G028082F04AtanPositive
    q11EdgeS005G028082F04AtanReduced_exact q11EdgeS005G028082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082F04AtanMagnitude = N3.frac (73287595921630755447589) (9870872568725000000000) := by simp only [q11EdgeS005G028082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 9870872568725000000000 < (73287595921630755447589 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G028082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G028082F04AtanShifted.lo = N3.frac (26775115017025103443901677043360078332960033399118909333035102675266094141307529229562208065402242365703442732402755917971145138567631860121521124467439209867309858743283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8909597eb5dd3b5f
  have hBridge24 : q11EdgeS005G028082F04AtanShifted.hi = N3.frac (26775115017219746040447451776732239011651140762213263511044686773032438033292191358559237702752807231008907196805853994960896949998392468908191011514796964232407741570061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bf1a62446e5f3da8
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (26775115017219746040447451776732239011651140762213263511044686773032438033292191358559237702752807231008907196805853994960896949998392468908191011514796964232407741570061 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (287371111361638990531451536773959471829948154131611695227667638621290168767173054580685092100034293347966201662757040623233401219757088425827917006858344096741508812956659 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G028082F04AtanShifted.hi) = N3.frac (287371111361638990531451536773959471829948154131611695227667638621290168767173054580685092100034293347966201662757040623233401219757088425827917006858344096741508812956659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (26775115017025103443901677043360078332960033399118909333035102675266094141307529229562208065402242365703442732402755917971145138567631860121521124467439209867309858743283 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (287371111361833633128997270002968851140195414719353396436734613676114956218200921866989320812763605536708602578093436448425068793764658004060456789475291474655917564959757 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G028082F04AtanShifted.lo) = N3.frac (287371111361833633128997270002968851140195414719353396436734613676114956218200921866989320812763605536708602578093436448425068793764658004060456789475291474655917564959757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G028082F04AtanPositive.lo = N3.frac (287371111361638990531451536773959471829948154131611695227667638621290168767173054580685092100034293347966201662757040623233401219757088425827917006858344096741508812956659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b57521af0cf4f3a7
  have hBridge46 : q11EdgeS005G028082F04AtanPositive.hi = N3.frac (287371111361833633128997270002968851140195414719353396436734613676114956218200921866989320812763605536708602578093436448425068793764658004060456789475291474655917564959757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_993fd58de4a8a8f5
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (287371111361638990531451536773959471829948154131611695227667638621290168767173054580685092100034293347966201662757040623233401219757088425827917006858344096741508812956659 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (287371111361638990531451536773959471829948154131611695227667638621290168767173054580685092100034293347966201662757040623233401219757088425827917006858344096741508812956659 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G028082F04AtanShifted.hi) = q11EdgeS005G028082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (287371111361833633128997270002968851140195414719353396436734613676114956218200921866989320812763605536708602578093436448425068793764658004060456789475291474655917564959757 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (287371111361833633128997270002968851140195414719353396436734613676114956218200921866989320812763605536708602578093436448425068793764658004060456789475291474655917564959757 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G028082F04AtanShifted.lo) = q11EdgeS005G028082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G028082F04AtanValue_exact : atanI q11EdgeS005G028082F04AtanArgument = q11EdgeS005G028082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G028082F04AtanArgument q11EdgeS005G028082F04AtanMagnitude q11EdgeS005G028082F04AtanPositive q11EdgeS005G028082F04AtanValue
    q11EdgeS005G028082F04AtanMagnitude_exact q11EdgeS005G028082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082F04AtanArgument = N3.frac (73287595921630755447589) (9870872568725000000000) := by simp only [q11EdgeS005G028082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 9870872568725000000000 ≤ (73287595921630755447589 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G028082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082F04AtanPositive.lo = N3.frac (287371111361638990531451536773959471829948154131611695227667638621290168767173054580685092100034293347966201662757040623233401219757088425827917006858344096741508812956659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b57521af0cf4f3a7
  have hBridge10 : q11EdgeS005G028082F04AtanPositive.hi = N3.frac (287371111361833633128997270002968851140195414719353396436734613676114956218200921866989320812763605536708602578093436448425068793764658004060456789475291474655917564959757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_993fd58de4a8a8f5
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1579904965094 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (287371111361638990531451536773959471829948154131611695227667638621290168767173054580685092100034293347966201662757040623233401219757088425827917006858344096741508812956659 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 123607311589064916432327913153630508609944506821833750651026186427423079356419751579585392902341681518258399276523040436298080704637920521647381360772440225656428560384 rfl
  have hInt13 : (287371111361638990531451536773959471829948154131611695227667638621290168767173054580685092100034293347966201662757040623233401219757088425827917006858344096741508812956659 : Int) * 1099511627776 < ((1579904965094 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 199868091815854661394798317016315775702868246904866878057990005275012391996393044935807704793757207958864894116085270848737681033213286789340526453903227559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS005G028082F04AtanPositive.lo) = N3.frac (1579904965094) 1099511627776 := root129_rdn_cert (1579904965094 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1579904965096 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (287371111361833633128997270002968851140195414719353396436734613676114956218200921866989320812763605536708602578093436448425068793764658004060456789475291474655917564959757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14143707446203343836756912365065830169860121311790154676798887477855852305669298149395431519277364813048042257455890640202093674824306646496474120903371359772639003410431 rfl
  have hInt17 : (287371111361833633128997270002968851140195414719353396436734613676114956218200921866989320812763605536708602578093436448425068793764658004060456789475291474655917564959757 : Int) * 1099511627776 ≤ (1579904965096 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 185847991681240382474473732564403576041618070099898557131842143983583962770080166537991858667382184827335110257905903248971885439093618063365699714360628640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS005G028082F04AtanPositive.hi) = N3.frac (1579904965096) 1099511627776 := root129_rup_cert (1579904965096 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G028082F04AtanValue.lo = N3.frac (789952482547) (549755813888) := by simp only [q11EdgeS005G028082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G028082F04AtanValue.hi = N3.frac (197488120637) (137438953472) := by simp only [q11EdgeS005G028082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1579904965094 : Int) * 549755813888 = (789952482547 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G028082F04AtanPositive.lo) = q11EdgeS005G028082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1579904965096 : Int) * 137438953472 = (197488120637 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G028082F04AtanPositive.hi) = q11EdgeS005G028082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G028082F04 : EV := ⟨⟨((3586699122621 : Rat) / 1099511627776), ((3586699122687 : Rat) / 1099511627776)⟩, ⟨((837664996239 : Rat) / 549755813888), ((418832498123 : Rat) / 274877906944)⟩, ⟨((789952482547 : Rat) / 549755813888), ((197488120637 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G028082F04AtU_exact : edge q11EdgeS005G028082F04U q11EdgeS005G028082Y = q11EdgeS005G028082F04 := by
  refine q11Edge082_exact q11EdgeS005G028082F04U q11EdgeS005G028082Y q11EdgeS005G028082F04LogArgument q11EdgeS005G028082F04AtanArgument q11EdgeS005G028082F04LogValue q11EdgeS005G028082F04AtanValue q11EdgeS005G028082F04
    q11EdgeS005G028082F04LogArgument_exact q11EdgeS005G028082F04AtanArgument_exact q11EdgeS005G028082F04LogValue_exact q11EdgeS005G028082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082F04U = N3.frac (73287595921630755447589) (16113808892737770805000) := by simp only [q11EdgeS005G028082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 16113808892737770805000 ≤ (73287595921630755447589 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G028082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (3222761778547554161 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 3222761778547554161 ≤ (1974174513745000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G028082F04LogValue.lo = N3.frac (837664996239) (274877906944) := by simp only [q11EdgeS005G028082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G028082F04LogValue.hi = N3.frac (418832498123) (137438953472) := by simp only [q11EdgeS005G028082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (837664996239 : Int) * (549755813888 : Int) = (837664996239 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F04LogValue.lo) = N3.frac (837664996239) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (418832498123 : Int) * (274877906944 : Int) = (418832498123 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F04LogValue.hi) = N3.frac (418832498123) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G028082F04AtanValue.lo = N3.frac (789952482547) (549755813888) := by simp only [q11EdgeS005G028082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G028082F04AtanValue.hi = N3.frac (197488120637) (137438953472) := by simp only [q11EdgeS005G028082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((837664996239 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (287909182351 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F04LogValue.lo) - (1 : Rat)) = N3.frac (287909182351) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (8858660122662745281461579939840000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (73287595921630755447589 : Int) * (287909182351 : Int) * (8858660122662745281461579939840000 : Int) = (21100171818267193075449788024301739 : Int) * 16113808892737770805000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F04LogValue.lo) - (1 : Rat))) = N3.frac (21100171818267193075449788024301739) (8858660122662745281461579939840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (27683312883321079004567437312 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1974174513745000000 : Int) * (789952482547 : Int) * (27683312883321079004567437312 : Int) = (24367250908029364439195546875 : Int) * 3222761778547554161 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G028082Y * q11EdgeS005G028082F04AtanValue.lo) = N3.frac (24367250908029364439195546875) (27683312883321079004567437312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8858660122662745281461579939840000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (27683312883321079004567437312 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (8858660122662745281461579939840000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((21100171818267193075449788024301739 : Int) * 27683312883321079004567437312 + (24367250908029364439195546875 : Int) * 8858660122662745281461579939840000) * (8858660122662745281461579939840000 : Int) = (28897692108836589695992363024301739 : Int) * 8858660122662745281461579939840000 * 27683312883321079004567437312 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082F04AtanValue.lo)) = N3.frac (28897692108836589695992363024301739) (8858660122662745281461579939840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((418832498123 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (143954591179 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F04LogValue.hi) - (1 : Rat)) = N3.frac (143954591179) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (4429330061331372640730789969920000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (73287595921630755447589 : Int) * (143954591179 : Int) * (4429330061331372640730789969920000 : Int) = (10550085909390103123450601656217431 : Int) * 16113808892737770805000 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeS005G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F04LogValue.hi) - (1 : Rat))) = N3.frac (10550085909390103123450601656217431) (4429330061331372640730789969920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (6920828220830269751141859328 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1974174513745000000 : Int) * (197488120637 : Int) * (6920828220830269751141859328 : Int) = (6091812727015052728993203125 : Int) * 3222761778547554161 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G028082Y * q11EdgeS005G028082F04AtanValue.hi) = N3.frac (6091812727015052728993203125) (6920828220830269751141859328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4429330061331372640730789969920000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (6920828220830269751141859328 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (4429330061331372640730789969920000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((10550085909390103123450601656217431 : Int) * 6920828220830269751141859328 + (6091812727015052728993203125 : Int) * 4429330061331372640730789969920000) * (4429330061331372640730789969920000 : Int) = (14448846054679736870006251656217431 : Int) * 4429330061331372640730789969920000 * 6920828220830269751141859328 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082F04AtanValue.hi)) = N3.frac (14448846054679736870006251656217431) (4429330061331372640730789969920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8858660122662745281461579939840000 : Nat) := by decide +kernel
  have hInt79 : (3586699122621 : Int) * 8858660122662745281461579939840000 ≤ (28897692108836589695992363024301739 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (28897692108836589695992363024301739 : Int) * 1099511627776 < ((3586699122621 : Int)+1) * 8858660122662745281461579939840000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082F04AtanValue.lo))) = N3.frac (3586699122621) 1099511627776 := root129_rdn_cert (3586699122621 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4429330061331372640730789969920000 : Nat) := by decide +kernel
  have hInt83 : ((3586699122687 : Int)-1) * 4429330061331372640730789969920000 < (14448846054679736870006251656217431 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (14448846054679736870006251656217431 : Int) * 1099511627776 ≤ (3586699122687 : Int) * 4429330061331372640730789969920000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082F04AtanValue.hi))) = N3.frac (3586699122687) 1099511627776 := root129_rup_cert (3586699122687 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G028082F04.g.lo = N3.frac (3586699122621) (1099511627776) := by simp only [q11EdgeS005G028082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (3586699122621 : Int) * 1099511627776 = (3586699122621 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082F04AtanValue.lo))) = q11EdgeS005G028082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G028082F04.g.hi = N3.frac (3586699122687) (1099511627776) := by simp only [q11EdgeS005G028082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3586699122687 : Int) * 1099511627776 = (3586699122687 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082F04AtanValue.hi))) = q11EdgeS005G028082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G028082F04.l.lo = N3.frac (837664996239) (549755813888) := by simp only [q11EdgeS005G028082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (837664996239 : Int) * 549755813888 = (837664996239 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F04LogValue.lo) = q11EdgeS005G028082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G028082F04.l.hi = N3.frac (418832498123) (274877906944) := by simp only [q11EdgeS005G028082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (418832498123 : Int) * 274877906944 = (418832498123 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F04LogValue.hi) = q11EdgeS005G028082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G028082F04.a.lo = N3.frac (789952482547) (549755813888) := by simp only [q11EdgeS005G028082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (789952482547 : Int) * 549755813888 = (789952482547 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G028082F04AtanValue.lo = q11EdgeS005G028082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G028082F04.a.hi = N3.frac (197488120637) (137438953472) := by simp only [q11EdgeS005G028082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (197488120637 : Int) * 137438953472 = (197488120637 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G028082F04AtanValue.hi = q11EdgeS005G028082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G028082F04_exact : edge (q11EdgeS005G028082X + frequencyEdge 4) q11EdgeS005G028082Y = q11EdgeS005G028082F04 := by
  rw [q11EdgeS005G028082F04U_exact]
  exact q11EdgeS005G028082F04AtU_exact

end Li2Lean.P0.Q11Data
end
