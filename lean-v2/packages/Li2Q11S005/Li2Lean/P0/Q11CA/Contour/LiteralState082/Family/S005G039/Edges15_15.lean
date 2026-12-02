/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G039.Coordinates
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

def q11EdgeS005G039082E2U : Rat := ((-71379430690724991742029599 : Rat) / 33202592173158307014245000)
def q11EdgeS005G039082E2LogArgument : Rat := ((5095893583197589169091640867546497732625143792100801 : Rat) / 1102412127017073268393229134119529166632920025000000)
def q11EdgeS005G039082E2AtanArgument : Rat := ((-71379430690724991742029599 : Rat) / 932983100370150000000000)
theorem q11EdgeS005G039082E2U_exact : q11EdgeS005G039082X - 2 = q11EdgeS005G039082E2U := by
  have hBridge1 : q11EdgeS005G039082X = N3.frac (-4974246344408377713539599) (33202592173158307014245000) := by simp only [q11EdgeS005G039082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-4974246344408377713539599 : Int) * 1 - (2 : Int) * 33202592173158307014245000) * (33202592173158307014245000 : Int) = (-71379430690724991742029599 : Int) * 33202592173158307014245000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G039082X - (2 : Rat)) = N3.frac (-71379430690724991742029599) (33202592173158307014245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G039082E2U = N3.frac (-71379430690724991742029599) (33202592173158307014245000) := by simp only [q11EdgeS005G039082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-71379430690724991742029599 : Int) * 33202592173158307014245000 = (-71379430690724991742029599 : Int) * 33202592173158307014245000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G039082X - (2 : Rat)) = q11EdgeS005G039082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G039082E2LogArgument_exact : q11EdgeS005G039082E2U ^ 2 + q11EdgeS005G039082Y ^ 2 = q11EdgeS005G039082E2LogArgument := by
  have hBridge1 : q11EdgeS005G039082E2U = N3.frac (-71379430690724991742029599) (33202592173158307014245000) := by simp only [q11EdgeS005G039082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-71379430690724991742029599 : Int) * (-71379430690724991742029599 : Int) * (1102412127017073268393229134119529166632920025000000 : Int) = (5095023125732012871702573856523997732625143792100801 : Int) * 33202592173158307014245000 * 33202592173158307014245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082E2U * q11EdgeS005G039082E2U) = N3.frac (5095023125732012871702573856523997732625143792100801) (1102412127017073268393229134119529166632920025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082E2U ^ 2) = (q11EdgeS005G039082E2U * q11EdgeS005G039082E2U) := pow_two q11EdgeS005G039082E2U
  have hBridge8 : (q11EdgeS005G039082E2U ^ 2) = N3.frac (5095023125732012871702573856523997732625143792100801) (1102412127017073268393229134119529166632920025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082Y = N3.frac (186596620074030000000) (6640518434631661402849) := by simp only [q11EdgeS005G039082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (44096485080682930735729165364781166665316801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (186596620074030000000 : Int) * (186596620074030000000 : Int) * (44096485080682930735729165364781166665316801 : Int) = (34818298623051895562680440900000000000000 : Int) * 6640518434631661402849 * 6640518434631661402849 := by decide +kernel
  have hBridge14 : (q11EdgeS005G039082Y * q11EdgeS005G039082Y) = N3.frac (34818298623051895562680440900000000000000) (44096485080682930735729165364781166665316801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G039082Y ^ 2) = (q11EdgeS005G039082Y * q11EdgeS005G039082Y) := pow_two q11EdgeS005G039082Y
  have hBridge16 : (q11EdgeS005G039082Y ^ 2) = N3.frac (34818298623051895562680440900000000000000) (44096485080682930735729165364781166665316801) := hBridge15.trans hBridge14
  have hInt17 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (44096485080682930735729165364781166665316801 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((5095023125732012871702573856523997732625143792100801 : Int) * 44096485080682930735729165364781166665316801 + (34818298623051895562680440900000000000000 : Int) * 1102412127017073268393229134119529166632920025000000) * (1102412127017073268393229134119529166632920025000000 : Int) = (5095893583197589169091640867546497732625143792100801 : Int) * 1102412127017073268393229134119529166632920025000000 * 44096485080682930735729165364781166665316801 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G039082E2U ^ 2) + (q11EdgeS005G039082Y ^ 2)) = N3.frac (5095893583197589169091640867546497732625143792100801) (1102412127017073268393229134119529166632920025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G039082E2LogArgument = N3.frac (5095893583197589169091640867546497732625143792100801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5095893583197589169091640867546497732625143792100801 : Int) * 1102412127017073268393229134119529166632920025000000 = (5095893583197589169091640867546497732625143792100801 : Int) * 1102412127017073268393229134119529166632920025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G039082E2U ^ 2) + (q11EdgeS005G039082Y ^ 2)) = q11EdgeS005G039082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G039082E2AtanArgument_exact : q11EdgeS005G039082E2U / q11EdgeS005G039082Y = q11EdgeS005G039082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G039082E2U = N3.frac (-71379430690724991742029599) (33202592173158307014245000) := by simp only [q11EdgeS005G039082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082Y = N3.frac (186596620074030000000) (6640518434631661402849) := by simp only [q11EdgeS005G039082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (186596620074030000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-71379430690724991742029599 : Int) * 6640518434631661402849 * (932983100370150000000000 : Int) = (-71379430690724991742029599 : Int) * 33202592173158307014245000 * (186596620074030000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082E2U / q11EdgeS005G039082Y) = N3.frac (-71379430690724991742029599) (932983100370150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G039082E2AtanArgument = N3.frac (-71379430690724991742029599) (932983100370150000000000) := by simp only [q11EdgeS005G039082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-71379430690724991742029599 : Int) * 932983100370150000000000 = (-71379430690724991742029599 : Int) * 932983100370150000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G039082E2U / q11EdgeS005G039082Y) = q11EdgeS005G039082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G039082E2LogK : Int := 2
def q11EdgeS005G039082E2LogDown : Rat := ((635310755311 : Rat) / 549755813888)
def q11EdgeS005G039082E2LogUp : Rat := ((1270621510623 : Rat) / 1099511627776)
def q11EdgeS005G039082E2LogY : Rat := ((85554941423 : Rat) / 1185066569199)
theorem q11EdgeS005G039082E2LogK_exact : logRed q11EdgeS005G039082E2LogArgument = q11EdgeS005G039082E2LogK := by
  have hBridge1 : q11EdgeS005G039082E2LogArgument = N3.frac (5095893583197589169091640867546497732625143792100801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1102412127017073268393229134119529166632920025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-280503368413768817322676225195791857614779843460799 : Int) * 5095893583197589169091640867546497732625143792100801 + (1296625173230606345592590397073972802348250145872420 : Int) * 1102412127017073268393229134119529166632920025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G039082E2LogArgument.num = (5095893583197589169091640867546497732625143792100801 : Int) ∧ q11EdgeS005G039082E2LogArgument.den = (1102412127017073268393229134119529166632920025000000 : Nat) := N3.canonical hInt2 (-280503368413768817322676225195791857614779843460799) (1296625173230606345592590397073972802348250145872420) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 171 ≤ 5095893583197589169091640867546497732625143792100801 := by decide +kernel
  have hInt6 : (5095893583197589169091640867546497732625143792100801 : Nat) < 2 ^ (171 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 5095893583197589169091640867546497732625143792100801 = 171 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 169 ≤ 1102412127017073268393229134119529166632920025000000 := by decide +kernel
  have hInt9 : (1102412127017073268393229134119529166632920025000000 : Nat) < 2 ^ (169 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1102412127017073268393229134119529166632920025000000 = 169 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4409648508068293073572916536478116666531680100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5095893583197589169091640867546497732625143792100801 : Int) * 1 * (4409648508068293073572916536478116666531680100000000 : Int) = (5095893583197589169091640867546497732625143792100801 : Int) * 1102412127017073268393229134119529166632920025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082E2LogArgument / pow2z (2 : Int)) = N3.frac (5095893583197589169091640867546497732625143792100801) (4409648508068293073572916536478116666531680100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4409648508068293073572916536478116666531680100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (5095893583197589169091640867546497732625143792100801 : Int) * 3 ≤ (4 : Int) * 4409648508068293073572916536478116666531680100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G039082E2LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (4409648508068293073572916536478116666531680100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 4409648508068293073572916536478116666531680100000000 ≤ (5095893583197589169091640867546497732625143792100801 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G039082E2LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (171 : Int) - 169 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G039082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G039082E2LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5095893583197589169091640867546497732625143792100801 : Int) - (Nat.log2 1102412127017073268393229134119529166632920025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G039082E2LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G039082E2LogDown_exact : rdn (q11EdgeS005G039082E2LogArgument / pow2z q11EdgeS005G039082E2LogK) = q11EdgeS005G039082E2LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G039082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G039082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G039082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082E2LogArgument = N3.frac (5095893583197589169091640867546497732625143792100801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4409648508068293073572916536478116666531680100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5095893583197589169091640867546497732625143792100801 : Int) * 1 * (4409648508068293073572916536478116666531680100000000 : Int) = (5095893583197589169091640867546497732625143792100801 : Int) * 1102412127017073268393229134119529166632920025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082E2LogArgument / pow2z q11EdgeS005G039082E2LogK) = N3.frac (5095893583197589169091640867546497732625143792100801) (4409648508068293073572916536478116666531680100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4409648508068293073572916536478116666531680100000000 : Nat) := by decide +kernel
  have hInt17 : (1270621510622 : Int) * 4409648508068293073572916536478116666531680100000000 ≤ (5095893583197589169091640867546497732625143792100801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (5095893583197589169091640867546497732625143792100801 : Int) * 1099511627776 < ((1270621510622 : Int)+1) * 4409648508068293073572916536478116666531680100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G039082E2LogArgument / pow2z q11EdgeS005G039082E2LogK)) = N3.frac (1270621510622) 1099511627776 := root129_rdn_cert (1270621510622 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G039082E2LogDown = N3.frac (635310755311) (549755813888) := by simp only [q11EdgeS005G039082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1270621510622 : Int) * 549755813888 = (635310755311 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G039082E2LogArgument / pow2z q11EdgeS005G039082E2LogK)) = q11EdgeS005G039082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G039082E2LogUp_exact : rup (q11EdgeS005G039082E2LogArgument / pow2z q11EdgeS005G039082E2LogK) = q11EdgeS005G039082E2LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G039082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G039082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G039082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082E2LogArgument = N3.frac (5095893583197589169091640867546497732625143792100801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4409648508068293073572916536478116666531680100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5095893583197589169091640867546497732625143792100801 : Int) * 1 * (4409648508068293073572916536478116666531680100000000 : Int) = (5095893583197589169091640867546497732625143792100801 : Int) * 1102412127017073268393229134119529166632920025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082E2LogArgument / pow2z q11EdgeS005G039082E2LogK) = N3.frac (5095893583197589169091640867546497732625143792100801) (4409648508068293073572916536478116666531680100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4409648508068293073572916536478116666531680100000000 : Nat) := by decide +kernel
  have hInt17 : ((1270621510623 : Int)-1) * 4409648508068293073572916536478116666531680100000000 < (5095893583197589169091640867546497732625143792100801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (5095893583197589169091640867546497732625143792100801 : Int) * 1099511627776 ≤ (1270621510623 : Int) * 4409648508068293073572916536478116666531680100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G039082E2LogArgument / pow2z q11EdgeS005G039082E2LogK)) = N3.frac (1270621510623) 1099511627776 := root129_rup_cert (1270621510623 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G039082E2LogUp = N3.frac (1270621510623) (1099511627776) := by simp only [q11EdgeS005G039082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1270621510623 : Int) * 1099511627776 = (1270621510623 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G039082E2LogArgument / pow2z q11EdgeS005G039082E2LogK)) = q11EdgeS005G039082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G039082E2LogY_exact : logCoordinate q11EdgeS005G039082E2LogDown = q11EdgeS005G039082E2LogY := by
  have hBridge1 : q11EdgeS005G039082E2LogDown = N3.frac (635310755311) (549755813888) := by simp only [q11EdgeS005G039082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((635310755311 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (85554941423 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G039082E2LogDown - (1 : Rat)) = N3.frac (85554941423) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((635310755311 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1185066569199 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G039082E2LogDown + (1 : Rat)) = N3.frac (1185066569199) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1185066569199 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1185066569199 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (85554941423 : Int) * 549755813888 * (1185066569199 : Int) = (85554941423 : Int) * 549755813888 * (1185066569199 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G039082E2LogDown - (1 : Rat)) / (q11EdgeS005G039082E2LogDown + (1 : Rat))) = N3.frac (85554941423) (1185066569199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G039082E2LogDown = ((q11EdgeS005G039082E2LogDown - (1 : Rat)) / (q11EdgeS005G039082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G039082E2LogDown = N3.frac (85554941423) (1185066569199) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G039082E2LogY = N3.frac (85554941423) (1185066569199) := by simp only [q11EdgeS005G039082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1185066569199 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1185066569199 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (85554941423 : Int) * 1185066569199 = (85554941423 : Int) * 1185066569199 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G039082E2LogDown = q11EdgeS005G039082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G039082E2LogH0 : Rat := ((100328686693009680637577144793086428565431669185052847903933346442281368195375483483207738276195590422955507429219021687132 : Rat) / 100154139278773818002411461172070847758045788550876864523235736544067890982777388350524175741644063333997338039914823646685)
def q11EdgeS005G039082E2LogH1 : Rat := ((23846421875850079436544472855554590939409451247861332056842153280754811268857381922213144862096543 : Rat) / 71315414268391876412271854781619950834293396263805917832123756812957373132131270945324624725050685)
def q11EdgeS005G039082E2LogH2 : Rat := ((10194085794857478972507935429253704637982884687540167330048653026452684512 : Rat) / 50780610256317485107072448791302817398984537753034500583789474380620054685)
def q11EdgeS005G039082E2LogH3 : Rat := ((7261174446890015689957889144367909350682239982845 : Rat) / 50622135007434064423521153358109194740332248122159)
def q11EdgeS005G039082E2LogH4 : Rat := ((574595827399296572663036 : Rat) / 5149403502587990270172537)
def q11EdgeS005G039082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G039082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G039082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G039082E2LogP1 : Rat := ((7319648001892961264929 : Rat) / 1404382773433088255501601)
def q11EdgeS005G039082E2LogP2 : Rat := ((53577246871615620277413352334521599725375041 : Rat) / 1972290974315612899617707273692566028844113563201)
def q11EdgeS005G039082E2LogP3 : Rat := ((392166588010747184741834902214883679709992330675786556630285237089 : Rat) / 2769851468526408278567588115889244585399156604710972759115789511670184801)
def q11EdgeS005G039082E2LogP4 : Rat := ((2870521382342045769804916355002698341223053177360784891822679844718902706190068105751681 : Rat) / 3889931687366829622487555715361088227325094341662140972661295826161311261752614778835888621366401)
def q11EdgeS005G039082E2LogP5 : Rat := ((21011206100650976421784956993014318924865586612772315219412398834661959222788406997275512888048361006128095649 : Rat) / 5462953051569480981949716063931137150438861193684192610358312902403703144515130273664955040453312545490763893086263108001)
def q11EdgeS005G039082E2LogP6 : Rat := ((153794632751991117541737610901724279911274790687628635696956616630546553175332665561280673992056939075060770477297031060336941193921 : Rat) / 7672077157697900510592679435774847930277010206181457708758303209796552344757323604740508924943311943196002294603386791026491780223992289491409601)
theorem q11EdgeS005G039082E2LogH6_exact : hsum (q11EdgeS005G039082E2LogY ^ 2) 6 0 = q11EdgeS005G039082E2LogH6 := by
  have hBridge1 : q11EdgeS005G039082E2LogY = N3.frac (85554941423) (1185066569199) := by simp only [q11EdgeS005G039082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1185066569199 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1185066569199 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1404382773433088255501601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (85554941423 : Int) * (85554941423 : Int) * (1404382773433088255501601 : Int) = (7319648001892961264929 : Int) * 1185066569199 * 1185066569199 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogY) = N3.frac (7319648001892961264929) (1404382773433088255501601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082E2LogY ^ 2) = (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogY) := pow_two q11EdgeS005G039082E2LogY
  have hBridge8 : (q11EdgeS005G039082E2LogY ^ 2) = N3.frac (7319648001892961264929) (1404382773433088255501601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G039082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G039082E2LogH5_exact : hsum (q11EdgeS005G039082E2LogY ^ 2) 5 1 = q11EdgeS005G039082E2LogH5 := by
  have hBridge1 : q11EdgeS005G039082E2LogY = N3.frac (85554941423) (1185066569199) := by simp only [q11EdgeS005G039082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1185066569199 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1185066569199 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1404382773433088255501601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (85554941423 : Int) * (85554941423 : Int) * (1404382773433088255501601 : Int) = (7319648001892961264929 : Int) * 1185066569199 * 1185066569199 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogY) = N3.frac (7319648001892961264929) (1404382773433088255501601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082E2LogY ^ 2) = (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogY) := pow_two q11EdgeS005G039082E2LogY
  have hBridge8 : (q11EdgeS005G039082E2LogY ^ 2) = N3.frac (7319648001892961264929) (1404382773433088255501601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1404382773433088255501601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7319648001892961264929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1404382773433088255501601 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082E2LogY ^ 2) * q11EdgeS005G039082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G039082E2LogY ^ 2) * q11EdgeS005G039082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G039082E2LogY ^ 2) * q11EdgeS005G039082E2LogH6)) = q11EdgeS005G039082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082E2LogY ^ 2) 5 0 q11EdgeS005G039082E2LogH6 q11EdgeS005G039082E2LogH5 q11EdgeS005G039082E2LogH6_exact hBridge32
theorem q11EdgeS005G039082E2LogH4_exact : hsum (q11EdgeS005G039082E2LogY ^ 2) 4 2 = q11EdgeS005G039082E2LogH4 := by
  have hBridge1 : q11EdgeS005G039082E2LogY = N3.frac (85554941423) (1185066569199) := by simp only [q11EdgeS005G039082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1185066569199 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1185066569199 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1404382773433088255501601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (85554941423 : Int) * (85554941423 : Int) * (1404382773433088255501601 : Int) = (7319648001892961264929 : Int) * 1185066569199 * 1185066569199 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogY) = N3.frac (7319648001892961264929) (1404382773433088255501601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082E2LogY ^ 2) = (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogY) := pow_two q11EdgeS005G039082E2LogY
  have hBridge8 : (q11EdgeS005G039082E2LogY ^ 2) = N3.frac (7319648001892961264929) (1404382773433088255501601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082E2LogH4 = N3.frac (574595827399296572663036) (5149403502587990270172537) := by simp only [q11EdgeS005G039082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1404382773433088255501601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15448210507763970810517611 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7319648001892961264929 : Int) * (1 : Int) * (15448210507763970810517611 : Int) = (7319648001892961264929 : Int) * 1404382773433088255501601 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082E2LogY ^ 2) * q11EdgeS005G039082E2LogH5) = N3.frac (7319648001892961264929) (15448210507763970810517611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15448210507763970810517611 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5149403502587990270172537 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15448210507763970810517611 + (7319648001892961264929 : Int) * 9) * (5149403502587990270172537 : Int) = (574595827399296572663036 : Int) * 9 * 15448210507763970810517611 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G039082E2LogY ^ 2) * q11EdgeS005G039082E2LogH5)) = N3.frac (574595827399296572663036) (5149403502587990270172537) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5149403502587990270172537 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5149403502587990270172537 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (574595827399296572663036 : Int) * 5149403502587990270172537 = (574595827399296572663036 : Int) * 5149403502587990270172537 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G039082E2LogY ^ 2) * q11EdgeS005G039082E2LogH5)) = q11EdgeS005G039082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082E2LogY ^ 2) 4 1 q11EdgeS005G039082E2LogH5 q11EdgeS005G039082E2LogH4 q11EdgeS005G039082E2LogH5_exact hBridge32
theorem q11EdgeS005G039082E2LogH3_exact : hsum (q11EdgeS005G039082E2LogY ^ 2) 3 3 = q11EdgeS005G039082E2LogH3 := by
  have hBridge1 : q11EdgeS005G039082E2LogY = N3.frac (85554941423) (1185066569199) := by simp only [q11EdgeS005G039082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1185066569199 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1185066569199 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1404382773433088255501601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (85554941423 : Int) * (85554941423 : Int) * (1404382773433088255501601 : Int) = (7319648001892961264929 : Int) * 1185066569199 * 1185066569199 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogY) = N3.frac (7319648001892961264929) (1404382773433088255501601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082E2LogY ^ 2) = (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogY) := pow_two q11EdgeS005G039082E2LogY
  have hBridge8 : (q11EdgeS005G039082E2LogY ^ 2) = N3.frac (7319648001892961264929) (1404382773433088255501601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082E2LogH3 = N3.frac (7261174446890015689957889144367909350682239982845) (50622135007434064423521153358109194740332248122159) := by simp only [q11EdgeS005G039082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082E2LogH4 = N3.frac (574595827399296572663036) (5149403502587990270172537) := by simp only [q11EdgeS005G039082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1404382773433088255501601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5149403502587990270172537 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7231733572490580631931593336872742105761749731737 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7319648001892961264929 : Int) * (574595827399296572663036 : Int) * (7231733572490580631931593336872742105761749731737 : Int) = (4205839199919294003756543927881034988641464444 : Int) * 1404382773433088255501601 * 5149403502587990270172537 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082E2LogY ^ 2) * q11EdgeS005G039082E2LogH4) = N3.frac (4205839199919294003756543927881034988641464444) (7231733572490580631931593336872742105761749731737) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7231733572490580631931593336872742105761749731737 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (50622135007434064423521153358109194740332248122159 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7231733572490580631931593336872742105761749731737 + (4205839199919294003756543927881034988641464444 : Int) * 7) * (50622135007434064423521153358109194740332248122159 : Int) = (7261174446890015689957889144367909350682239982845 : Int) * 7 * 7231733572490580631931593336872742105761749731737 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G039082E2LogY ^ 2) * q11EdgeS005G039082E2LogH4)) = N3.frac (7261174446890015689957889144367909350682239982845) (50622135007434064423521153358109194740332248122159) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50622135007434064423521153358109194740332248122159 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (50622135007434064423521153358109194740332248122159 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7261174446890015689957889144367909350682239982845 : Int) * 50622135007434064423521153358109194740332248122159 = (7261174446890015689957889144367909350682239982845 : Int) * 50622135007434064423521153358109194740332248122159 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G039082E2LogY ^ 2) * q11EdgeS005G039082E2LogH4)) = q11EdgeS005G039082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082E2LogY ^ 2) 3 2 q11EdgeS005G039082E2LogH4 q11EdgeS005G039082E2LogH3 q11EdgeS005G039082E2LogH4_exact hBridge32
theorem q11EdgeS005G039082E2LogH2_exact : hsum (q11EdgeS005G039082E2LogY ^ 2) 2 4 = q11EdgeS005G039082E2LogH2 := by
  have hBridge1 : q11EdgeS005G039082E2LogY = N3.frac (85554941423) (1185066569199) := by simp only [q11EdgeS005G039082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1185066569199 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1185066569199 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1404382773433088255501601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (85554941423 : Int) * (85554941423 : Int) * (1404382773433088255501601 : Int) = (7319648001892961264929 : Int) * 1185066569199 * 1185066569199 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogY) = N3.frac (7319648001892961264929) (1404382773433088255501601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082E2LogY ^ 2) = (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogY) := pow_two q11EdgeS005G039082E2LogY
  have hBridge8 : (q11EdgeS005G039082E2LogY ^ 2) = N3.frac (7319648001892961264929) (1404382773433088255501601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082E2LogH2 = N3.frac (10194085794857478972507935429253704637982884687540167330048653026452684512) (50780610256317485107072448791302817398984537753034500583789474380620054685) := by simp only [q11EdgeS005G039082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082E2LogH3 = N3.frac (7261174446890015689957889144367909350682239982845) (50622135007434064423521153358109194740332248122159) := by simp only [q11EdgeS005G039082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1404382773433088255501601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (50622135007434064423521153358109194740332248122159 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10156122051263497021414489758260563479796907550606900116757894876124010937 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7319648001892961264929 : Int) * (7261174446890015689957889144367909350682239982845 : Int) * (10156122051263497021414489758260563479796907550606900116757894876124010937 : Int) = (7592748718796390218689134198628231637195427386653442658151630065734715 : Int) * 1404382773433088255501601 * 50622135007434064423521153358109194740332248122159 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082E2LogY ^ 2) * q11EdgeS005G039082E2LogH3) = N3.frac (7592748718796390218689134198628231637195427386653442658151630065734715) (10156122051263497021414489758260563479796907550606900116757894876124010937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10156122051263497021414489758260563479796907550606900116757894876124010937 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (50780610256317485107072448791302817398984537753034500583789474380620054685 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10156122051263497021414489758260563479796907550606900116757894876124010937 + (7592748718796390218689134198628231637195427386653442658151630065734715 : Int) * 5) * (50780610256317485107072448791302817398984537753034500583789474380620054685 : Int) = (10194085794857478972507935429253704637982884687540167330048653026452684512 : Int) * 5 * 10156122051263497021414489758260563479796907550606900116757894876124010937 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G039082E2LogY ^ 2) * q11EdgeS005G039082E2LogH3)) = N3.frac (10194085794857478972507935429253704637982884687540167330048653026452684512) (50780610256317485107072448791302817398984537753034500583789474380620054685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50780610256317485107072448791302817398984537753034500583789474380620054685 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (50780610256317485107072448791302817398984537753034500583789474380620054685 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10194085794857478972507935429253704637982884687540167330048653026452684512 : Int) * 50780610256317485107072448791302817398984537753034500583789474380620054685 = (10194085794857478972507935429253704637982884687540167330048653026452684512 : Int) * 50780610256317485107072448791302817398984537753034500583789474380620054685 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G039082E2LogY ^ 2) * q11EdgeS005G039082E2LogH3)) = q11EdgeS005G039082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082E2LogY ^ 2) 2 3 q11EdgeS005G039082E2LogH3 q11EdgeS005G039082E2LogH2 q11EdgeS005G039082E2LogH3_exact hBridge32
theorem q11EdgeS005G039082E2LogH1_exact : hsum (q11EdgeS005G039082E2LogY ^ 2) 1 5 = q11EdgeS005G039082E2LogH1 := by
  have hBridge1 : q11EdgeS005G039082E2LogY = N3.frac (85554941423) (1185066569199) := by simp only [q11EdgeS005G039082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1185066569199 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1185066569199 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1404382773433088255501601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (85554941423 : Int) * (85554941423 : Int) * (1404382773433088255501601 : Int) = (7319648001892961264929 : Int) * 1185066569199 * 1185066569199 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogY) = N3.frac (7319648001892961264929) (1404382773433088255501601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082E2LogY ^ 2) = (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogY) := pow_two q11EdgeS005G039082E2LogY
  have hBridge8 : (q11EdgeS005G039082E2LogY ^ 2) = N3.frac (7319648001892961264929) (1404382773433088255501601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082E2LogH1 = N3.frac (23846421875850079436544472855554590939409451247861332056842153280754811268857381922213144862096543) (71315414268391876412271854781619950834293396263805917832123756812957373132131270945324624725050685) := by simp only [q11EdgeS005G039082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082E2LogH2 = N3.frac (10194085794857478972507935429253704637982884687540167330048653026452684512) (50780610256317485107072448791302817398984537753034500583789474380620054685) := by simp only [q11EdgeS005G039082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1404382773433088255501601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (50780610256317485107072448791302817398984537753034500583789474380620054685 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (71315414268391876412271854781619950834293396263805917832123756812957373132131270945324624725050685 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7319648001892961264929 : Int) * (10194085794857478972507935429253704637982884687540167330048653026452684512 : Int) * (71315414268391876412271854781619950834293396263805917832123756812957373132131270945324624725050685 : Int) = (74617119719453965787187928347940661311652493259359446134234343102353558146958273771603287079648 : Int) * 1404382773433088255501601 * 50780610256317485107072448791302817398984537753034500583789474380620054685 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082E2LogY ^ 2) * q11EdgeS005G039082E2LogH2) = N3.frac (74617119719453965787187928347940661311652493259359446134234343102353558146958273771603287079648) (71315414268391876412271854781619950834293396263805917832123756812957373132131270945324624725050685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (71315414268391876412271854781619950834293396263805917832123756812957373132131270945324624725050685 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (71315414268391876412271854781619950834293396263805917832123756812957373132131270945324624725050685 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 71315414268391876412271854781619950834293396263805917832123756812957373132131270945324624725050685 + (74617119719453965787187928347940661311652493259359446134234343102353558146958273771603287079648 : Int) * 3) * (71315414268391876412271854781619950834293396263805917832123756812957373132131270945324624725050685 : Int) = (23846421875850079436544472855554590939409451247861332056842153280754811268857381922213144862096543 : Int) * 3 * 71315414268391876412271854781619950834293396263805917832123756812957373132131270945324624725050685 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G039082E2LogY ^ 2) * q11EdgeS005G039082E2LogH2)) = N3.frac (23846421875850079436544472855554590939409451247861332056842153280754811268857381922213144862096543) (71315414268391876412271854781619950834293396263805917832123756812957373132131270945324624725050685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71315414268391876412271854781619950834293396263805917832123756812957373132131270945324624725050685 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (71315414268391876412271854781619950834293396263805917832123756812957373132131270945324624725050685 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (23846421875850079436544472855554590939409451247861332056842153280754811268857381922213144862096543 : Int) * 71315414268391876412271854781619950834293396263805917832123756812957373132131270945324624725050685 = (23846421875850079436544472855554590939409451247861332056842153280754811268857381922213144862096543 : Int) * 71315414268391876412271854781619950834293396263805917832123756812957373132131270945324624725050685 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G039082E2LogY ^ 2) * q11EdgeS005G039082E2LogH2)) = q11EdgeS005G039082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082E2LogY ^ 2) 1 4 q11EdgeS005G039082E2LogH2 q11EdgeS005G039082E2LogH1 q11EdgeS005G039082E2LogH2_exact hBridge32
theorem q11EdgeS005G039082E2LogH0_exact : hsum (q11EdgeS005G039082E2LogY ^ 2) 0 6 = q11EdgeS005G039082E2LogH0 := by
  have hBridge1 : q11EdgeS005G039082E2LogY = N3.frac (85554941423) (1185066569199) := by simp only [q11EdgeS005G039082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1185066569199 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1185066569199 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1404382773433088255501601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (85554941423 : Int) * (85554941423 : Int) * (1404382773433088255501601 : Int) = (7319648001892961264929 : Int) * 1185066569199 * 1185066569199 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogY) = N3.frac (7319648001892961264929) (1404382773433088255501601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082E2LogY ^ 2) = (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogY) := pow_two q11EdgeS005G039082E2LogY
  have hBridge8 : (q11EdgeS005G039082E2LogY ^ 2) = N3.frac (7319648001892961264929) (1404382773433088255501601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082E2LogH0 = N3.frac (100328686693009680637577144793086428565431669185052847903933346442281368195375483483207738276195590422955507429219021687132) (100154139278773818002411461172070847758045788550876864523235736544067890982777388350524175741644063333997338039914823646685) := by simp only [q11EdgeS005G039082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082E2LogH1 = N3.frac (23846421875850079436544472855554590939409451247861332056842153280754811268857381922213144862096543) (71315414268391876412271854781619950834293396263805917832123756812957373132131270945324624725050685) := by simp only [q11EdgeS005G039082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1404382773433088255501601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (71315414268391876412271854781619950834293396263805917832123756812957373132131270945324624725050685 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (100154139278773818002411461172070847758045788550876864523235736544067890982777388350524175741644063333997338039914823646685 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7319648001892961264929 : Int) * (23846421875850079436544472855554590939409451247861332056842153280754811268857381922213144862096543 : Int) * (100154139278773818002411461172070847758045788550876864523235736544067890982777388350524175741644063333997338039914823646685 : Int) = (174547414235862635165683621015580807385880634175983380697609898213477212598095132683562534551527088958169389304198040447 : Int) * 1404382773433088255501601 * 71315414268391876412271854781619950834293396263805917832123756812957373132131270945324624725050685 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082E2LogY ^ 2) * q11EdgeS005G039082E2LogH1) = N3.frac (174547414235862635165683621015580807385880634175983380697609898213477212598095132683562534551527088958169389304198040447) (100154139278773818002411461172070847758045788550876864523235736544067890982777388350524175741644063333997338039914823646685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (100154139278773818002411461172070847758045788550876864523235736544067890982777388350524175741644063333997338039914823646685 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100154139278773818002411461172070847758045788550876864523235736544067890982777388350524175741644063333997338039914823646685 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 100154139278773818002411461172070847758045788550876864523235736544067890982777388350524175741644063333997338039914823646685 + (174547414235862635165683621015580807385880634175983380697609898213477212598095132683562534551527088958169389304198040447 : Int) * 1) * (100154139278773818002411461172070847758045788550876864523235736544067890982777388350524175741644063333997338039914823646685 : Int) = (100328686693009680637577144793086428565431669185052847903933346442281368195375483483207738276195590422955507429219021687132 : Int) * 1 * 100154139278773818002411461172070847758045788550876864523235736544067890982777388350524175741644063333997338039914823646685 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G039082E2LogY ^ 2) * q11EdgeS005G039082E2LogH1)) = N3.frac (100328686693009680637577144793086428565431669185052847903933346442281368195375483483207738276195590422955507429219021687132) (100154139278773818002411461172070847758045788550876864523235736544067890982777388350524175741644063333997338039914823646685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (100154139278773818002411461172070847758045788550876864523235736544067890982777388350524175741644063333997338039914823646685 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (100154139278773818002411461172070847758045788550876864523235736544067890982777388350524175741644063333997338039914823646685 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (100328686693009680637577144793086428565431669185052847903933346442281368195375483483207738276195590422955507429219021687132 : Int) * 100154139278773818002411461172070847758045788550876864523235736544067890982777388350524175741644063333997338039914823646685 = (100328686693009680637577144793086428565431669185052847903933346442281368195375483483207738276195590422955507429219021687132 : Int) * 100154139278773818002411461172070847758045788550876864523235736544067890982777388350524175741644063333997338039914823646685 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G039082E2LogY ^ 2) * q11EdgeS005G039082E2LogH1)) = q11EdgeS005G039082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082E2LogY ^ 2) 0 5 q11EdgeS005G039082E2LogH1 q11EdgeS005G039082E2LogH0 q11EdgeS005G039082E2LogH1_exact hBridge32
theorem q11EdgeS005G039082E2LogP0_exact : (q11EdgeS005G039082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G039082E2LogP0 := by
  have hBridge1 : q11EdgeS005G039082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G039082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G039082E2LogP1_exact : (q11EdgeS005G039082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G039082E2LogP1 := by
  have hBridge1 : q11EdgeS005G039082E2LogP1 = N3.frac (7319648001892961264929) (1404382773433088255501601) := by simp only [q11EdgeS005G039082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082E2LogY = N3.frac (85554941423) (1185066569199) := by simp only [q11EdgeS005G039082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1185066569199 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1185066569199 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1404382773433088255501601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (85554941423 : Int) * (85554941423 : Int) * (1404382773433088255501601 : Int) = (7319648001892961264929 : Int) * 1185066569199 * 1185066569199 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogY) = N3.frac (7319648001892961264929) (1404382773433088255501601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082E2LogY ^ 2) = (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogY) := pow_two q11EdgeS005G039082E2LogY
  have hBridge10 : (q11EdgeS005G039082E2LogY ^ 2) = N3.frac (7319648001892961264929) (1404382773433088255501601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1404382773433088255501601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1404382773433088255501601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (7319648001892961264929 : Int) * (1404382773433088255501601 : Int) = (7319648001892961264929 : Int) * 1 * 1404382773433088255501601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082E2LogP0 * (q11EdgeS005G039082E2LogY ^ 2)) = N3.frac (7319648001892961264929) (1404382773433088255501601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1404382773433088255501601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1404382773433088255501601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7319648001892961264929 : Int) * 1404382773433088255501601 = (7319648001892961264929 : Int) * 1404382773433088255501601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082E2LogP0 * (q11EdgeS005G039082E2LogY ^ 2)) = q11EdgeS005G039082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082E2LogY ^ 2) 0 q11EdgeS005G039082E2LogP0 q11EdgeS005G039082E2LogP1 q11EdgeS005G039082E2LogP0_exact hBridge19
theorem q11EdgeS005G039082E2LogP2_exact : (q11EdgeS005G039082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G039082E2LogP2 := by
  have hBridge1 : q11EdgeS005G039082E2LogP2 = N3.frac (53577246871615620277413352334521599725375041) (1972290974315612899617707273692566028844113563201) := by simp only [q11EdgeS005G039082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082E2LogP1 = N3.frac (7319648001892961264929) (1404382773433088255501601) := by simp only [q11EdgeS005G039082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082E2LogY = N3.frac (85554941423) (1185066569199) := by simp only [q11EdgeS005G039082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1185066569199 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1185066569199 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1404382773433088255501601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (85554941423 : Int) * (85554941423 : Int) * (1404382773433088255501601 : Int) = (7319648001892961264929 : Int) * 1185066569199 * 1185066569199 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogY) = N3.frac (7319648001892961264929) (1404382773433088255501601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082E2LogY ^ 2) = (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogY) := pow_two q11EdgeS005G039082E2LogY
  have hBridge10 : (q11EdgeS005G039082E2LogY ^ 2) = N3.frac (7319648001892961264929) (1404382773433088255501601) := hBridge9.trans hBridge8
  have hInt11 : (1404382773433088255501601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1404382773433088255501601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1972290974315612899617707273692566028844113563201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7319648001892961264929 : Int) * (7319648001892961264929 : Int) * (1972290974315612899617707273692566028844113563201 : Int) = (53577246871615620277413352334521599725375041 : Int) * 1404382773433088255501601 * 1404382773433088255501601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082E2LogP1 * (q11EdgeS005G039082E2LogY ^ 2)) = N3.frac (53577246871615620277413352334521599725375041) (1972290974315612899617707273692566028844113563201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1972290974315612899617707273692566028844113563201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1972290974315612899617707273692566028844113563201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (53577246871615620277413352334521599725375041 : Int) * 1972290974315612899617707273692566028844113563201 = (53577246871615620277413352334521599725375041 : Int) * 1972290974315612899617707273692566028844113563201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082E2LogP1 * (q11EdgeS005G039082E2LogY ^ 2)) = q11EdgeS005G039082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082E2LogY ^ 2) 1 q11EdgeS005G039082E2LogP1 q11EdgeS005G039082E2LogP2 q11EdgeS005G039082E2LogP1_exact hBridge19
theorem q11EdgeS005G039082E2LogP3_exact : (q11EdgeS005G039082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G039082E2LogP3 := by
  have hBridge1 : q11EdgeS005G039082E2LogP3 = N3.frac (392166588010747184741834902214883679709992330675786556630285237089) (2769851468526408278567588115889244585399156604710972759115789511670184801) := by simp only [q11EdgeS005G039082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082E2LogP2 = N3.frac (53577246871615620277413352334521599725375041) (1972290974315612899617707273692566028844113563201) := by simp only [q11EdgeS005G039082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082E2LogY = N3.frac (85554941423) (1185066569199) := by simp only [q11EdgeS005G039082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1185066569199 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1185066569199 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1404382773433088255501601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (85554941423 : Int) * (85554941423 : Int) * (1404382773433088255501601 : Int) = (7319648001892961264929 : Int) * 1185066569199 * 1185066569199 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogY) = N3.frac (7319648001892961264929) (1404382773433088255501601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082E2LogY ^ 2) = (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogY) := pow_two q11EdgeS005G039082E2LogY
  have hBridge10 : (q11EdgeS005G039082E2LogY ^ 2) = N3.frac (7319648001892961264929) (1404382773433088255501601) := hBridge9.trans hBridge8
  have hInt11 : (1972290974315612899617707273692566028844113563201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1404382773433088255501601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2769851468526408278567588115889244585399156604710972759115789511670184801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (53577246871615620277413352334521599725375041 : Int) * (7319648001892961264929 : Int) * (2769851468526408278567588115889244585399156604710972759115789511670184801 : Int) = (392166588010747184741834902214883679709992330675786556630285237089 : Int) * 1972290974315612899617707273692566028844113563201 * 1404382773433088255501601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082E2LogP2 * (q11EdgeS005G039082E2LogY ^ 2)) = N3.frac (392166588010747184741834902214883679709992330675786556630285237089) (2769851468526408278567588115889244585399156604710972759115789511670184801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2769851468526408278567588115889244585399156604710972759115789511670184801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2769851468526408278567588115889244585399156604710972759115789511670184801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (392166588010747184741834902214883679709992330675786556630285237089 : Int) * 2769851468526408278567588115889244585399156604710972759115789511670184801 = (392166588010747184741834902214883679709992330675786556630285237089 : Int) * 2769851468526408278567588115889244585399156604710972759115789511670184801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082E2LogP2 * (q11EdgeS005G039082E2LogY ^ 2)) = q11EdgeS005G039082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082E2LogY ^ 2) 2 q11EdgeS005G039082E2LogP2 q11EdgeS005G039082E2LogP3 q11EdgeS005G039082E2LogP2_exact hBridge19
theorem q11EdgeS005G039082E2LogP4_exact : (q11EdgeS005G039082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G039082E2LogP4 := by
  have hBridge1 : q11EdgeS005G039082E2LogP4 = N3.frac (2870521382342045769804916355002698341223053177360784891822679844718902706190068105751681) (3889931687366829622487555715361088227325094341662140972661295826161311261752614778835888621366401) := by simp only [q11EdgeS005G039082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082E2LogP3 = N3.frac (392166588010747184741834902214883679709992330675786556630285237089) (2769851468526408278567588115889244585399156604710972759115789511670184801) := by simp only [q11EdgeS005G039082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082E2LogY = N3.frac (85554941423) (1185066569199) := by simp only [q11EdgeS005G039082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1185066569199 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1185066569199 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1404382773433088255501601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (85554941423 : Int) * (85554941423 : Int) * (1404382773433088255501601 : Int) = (7319648001892961264929 : Int) * 1185066569199 * 1185066569199 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogY) = N3.frac (7319648001892961264929) (1404382773433088255501601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082E2LogY ^ 2) = (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogY) := pow_two q11EdgeS005G039082E2LogY
  have hBridge10 : (q11EdgeS005G039082E2LogY ^ 2) = N3.frac (7319648001892961264929) (1404382773433088255501601) := hBridge9.trans hBridge8
  have hInt11 : (2769851468526408278567588115889244585399156604710972759115789511670184801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1404382773433088255501601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3889931687366829622487555715361088227325094341662140972661295826161311261752614778835888621366401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (392166588010747184741834902214883679709992330675786556630285237089 : Int) * (7319648001892961264929 : Int) * (3889931687366829622487555715361088227325094341662140972661295826161311261752614778835888621366401 : Int) = (2870521382342045769804916355002698341223053177360784891822679844718902706190068105751681 : Int) * 2769851468526408278567588115889244585399156604710972759115789511670184801 * 1404382773433088255501601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082E2LogP3 * (q11EdgeS005G039082E2LogY ^ 2)) = N3.frac (2870521382342045769804916355002698341223053177360784891822679844718902706190068105751681) (3889931687366829622487555715361088227325094341662140972661295826161311261752614778835888621366401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3889931687366829622487555715361088227325094341662140972661295826161311261752614778835888621366401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3889931687366829622487555715361088227325094341662140972661295826161311261752614778835888621366401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2870521382342045769804916355002698341223053177360784891822679844718902706190068105751681 : Int) * 3889931687366829622487555715361088227325094341662140972661295826161311261752614778835888621366401 = (2870521382342045769804916355002698341223053177360784891822679844718902706190068105751681 : Int) * 3889931687366829622487555715361088227325094341662140972661295826161311261752614778835888621366401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082E2LogP3 * (q11EdgeS005G039082E2LogY ^ 2)) = q11EdgeS005G039082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082E2LogY ^ 2) 3 q11EdgeS005G039082E2LogP3 q11EdgeS005G039082E2LogP4 q11EdgeS005G039082E2LogP3_exact hBridge19
theorem q11EdgeS005G039082E2LogP5_exact : (q11EdgeS005G039082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G039082E2LogP5 := by
  have hBridge1 : q11EdgeS005G039082E2LogP5 = N3.frac (21011206100650976421784956993014318924865586612772315219412398834661959222788406997275512888048361006128095649) (5462953051569480981949716063931137150438861193684192610358312902403703144515130273664955040453312545490763893086263108001) := by simp only [q11EdgeS005G039082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082E2LogP4 = N3.frac (2870521382342045769804916355002698341223053177360784891822679844718902706190068105751681) (3889931687366829622487555715361088227325094341662140972661295826161311261752614778835888621366401) := by simp only [q11EdgeS005G039082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082E2LogY = N3.frac (85554941423) (1185066569199) := by simp only [q11EdgeS005G039082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1185066569199 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1185066569199 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1404382773433088255501601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (85554941423 : Int) * (85554941423 : Int) * (1404382773433088255501601 : Int) = (7319648001892961264929 : Int) * 1185066569199 * 1185066569199 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogY) = N3.frac (7319648001892961264929) (1404382773433088255501601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082E2LogY ^ 2) = (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogY) := pow_two q11EdgeS005G039082E2LogY
  have hBridge10 : (q11EdgeS005G039082E2LogY ^ 2) = N3.frac (7319648001892961264929) (1404382773433088255501601) := hBridge9.trans hBridge8
  have hInt11 : (3889931687366829622487555715361088227325094341662140972661295826161311261752614778835888621366401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1404382773433088255501601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5462953051569480981949716063931137150438861193684192610358312902403703144515130273664955040453312545490763893086263108001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2870521382342045769804916355002698341223053177360784891822679844718902706190068105751681 : Int) * (7319648001892961264929 : Int) * (5462953051569480981949716063931137150438861193684192610358312902403703144515130273664955040453312545490763893086263108001 : Int) = (21011206100650976421784956993014318924865586612772315219412398834661959222788406997275512888048361006128095649 : Int) * 3889931687366829622487555715361088227325094341662140972661295826161311261752614778835888621366401 * 1404382773433088255501601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082E2LogP4 * (q11EdgeS005G039082E2LogY ^ 2)) = N3.frac (21011206100650976421784956993014318924865586612772315219412398834661959222788406997275512888048361006128095649) (5462953051569480981949716063931137150438861193684192610358312902403703144515130273664955040453312545490763893086263108001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5462953051569480981949716063931137150438861193684192610358312902403703144515130273664955040453312545490763893086263108001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5462953051569480981949716063931137150438861193684192610358312902403703144515130273664955040453312545490763893086263108001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21011206100650976421784956993014318924865586612772315219412398834661959222788406997275512888048361006128095649 : Int) * 5462953051569480981949716063931137150438861193684192610358312902403703144515130273664955040453312545490763893086263108001 = (21011206100650976421784956993014318924865586612772315219412398834661959222788406997275512888048361006128095649 : Int) * 5462953051569480981949716063931137150438861193684192610358312902403703144515130273664955040453312545490763893086263108001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082E2LogP4 * (q11EdgeS005G039082E2LogY ^ 2)) = q11EdgeS005G039082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082E2LogY ^ 2) 4 q11EdgeS005G039082E2LogP4 q11EdgeS005G039082E2LogP5 q11EdgeS005G039082E2LogP4_exact hBridge19
theorem q11EdgeS005G039082E2LogP6_exact : (q11EdgeS005G039082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G039082E2LogP6 := by
  have hBridge1 : q11EdgeS005G039082E2LogP6 = N3.frac (153794632751991117541737610901724279911274790687628635696956616630546553175332665561280673992056939075060770477297031060336941193921) (7672077157697900510592679435774847930277010206181457708758303209796552344757323604740508924943311943196002294603386791026491780223992289491409601) := by simp only [q11EdgeS005G039082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082E2LogP5 = N3.frac (21011206100650976421784956993014318924865586612772315219412398834661959222788406997275512888048361006128095649) (5462953051569480981949716063931137150438861193684192610358312902403703144515130273664955040453312545490763893086263108001) := by simp only [q11EdgeS005G039082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082E2LogY = N3.frac (85554941423) (1185066569199) := by simp only [q11EdgeS005G039082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1185066569199 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1185066569199 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1404382773433088255501601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (85554941423 : Int) * (85554941423 : Int) * (1404382773433088255501601 : Int) = (7319648001892961264929 : Int) * 1185066569199 * 1185066569199 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogY) = N3.frac (7319648001892961264929) (1404382773433088255501601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082E2LogY ^ 2) = (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogY) := pow_two q11EdgeS005G039082E2LogY
  have hBridge10 : (q11EdgeS005G039082E2LogY ^ 2) = N3.frac (7319648001892961264929) (1404382773433088255501601) := hBridge9.trans hBridge8
  have hInt11 : (5462953051569480981949716063931137150438861193684192610358312902403703144515130273664955040453312545490763893086263108001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1404382773433088255501601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7672077157697900510592679435774847930277010206181457708758303209796552344757323604740508924943311943196002294603386791026491780223992289491409601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21011206100650976421784956993014318924865586612772315219412398834661959222788406997275512888048361006128095649 : Int) * (7319648001892961264929 : Int) * (7672077157697900510592679435774847930277010206181457708758303209796552344757323604740508924943311943196002294603386791026491780223992289491409601 : Int) = (153794632751991117541737610901724279911274790687628635696956616630546553175332665561280673992056939075060770477297031060336941193921 : Int) * 5462953051569480981949716063931137150438861193684192610358312902403703144515130273664955040453312545490763893086263108001 * 1404382773433088255501601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082E2LogP5 * (q11EdgeS005G039082E2LogY ^ 2)) = N3.frac (153794632751991117541737610901724279911274790687628635696956616630546553175332665561280673992056939075060770477297031060336941193921) (7672077157697900510592679435774847930277010206181457708758303209796552344757323604740508924943311943196002294603386791026491780223992289491409601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7672077157697900510592679435774847930277010206181457708758303209796552344757323604740508924943311943196002294603386791026491780223992289491409601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7672077157697900510592679435774847930277010206181457708758303209796552344757323604740508924943311943196002294603386791026491780223992289491409601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (153794632751991117541737610901724279911274790687628635696956616630546553175332665561280673992056939075060770477297031060336941193921 : Int) * 7672077157697900510592679435774847930277010206181457708758303209796552344757323604740508924943311943196002294603386791026491780223992289491409601 = (153794632751991117541737610901724279911274790687628635696956616630546553175332665561280673992056939075060770477297031060336941193921 : Int) * 7672077157697900510592679435774847930277010206181457708758303209796552344757323604740508924943311943196002294603386791026491780223992289491409601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082E2LogP5 * (q11EdgeS005G039082E2LogY ^ 2)) = q11EdgeS005G039082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082E2LogY ^ 2) 5 q11EdgeS005G039082E2LogP5 q11EdgeS005G039082E2LogP6 q11EdgeS005G039082E2LogP5_exact hBridge19
def q11EdgeS005G039082E2LogPositive : QI := ⟨((841640094699 : Rat) / 549755813888), ((210410023675 : Rat) / 137438953472)⟩
theorem q11EdgeS005G039082E2LogPositive_exact : logPos q11EdgeS005G039082E2LogArgument q11EdgeS005G039082E2LogK = q11EdgeS005G039082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G039082E2LogArgument q11EdgeS005G039082E2LogK q11EdgeS005G039082E2LogDown q11EdgeS005G039082E2LogUp q11EdgeS005G039082E2LogY q11EdgeS005G039082E2LogH0 q11EdgeS005G039082E2LogP6 q11EdgeS005G039082E2LogPositive
    q11EdgeS005G039082E2LogDown_exact q11EdgeS005G039082E2LogUp_exact q11EdgeS005G039082E2LogY_exact q11EdgeS005G039082E2LogH0_exact q11EdgeS005G039082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082E2LogDown = N3.frac (635310755311) (549755813888) := by simp only [q11EdgeS005G039082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082E2LogUp = N3.frac (1270621510623) (1099511627776) := by simp only [q11EdgeS005G039082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G039082E2LogY = N3.frac (85554941423) (1185066569199) := by simp only [q11EdgeS005G039082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G039082E2LogH0 = N3.frac (100328686693009680637577144793086428565431669185052847903933346442281368195375483483207738276195590422955507429219021687132) (100154139278773818002411461172070847758045788550876864523235736544067890982777388350524175741644063333997338039914823646685) := by simp only [q11EdgeS005G039082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G039082E2LogP6 = N3.frac (153794632751991117541737610901724279911274790687628635696956616630546553175332665561280673992056939075060770477297031060336941193921) (7672077157697900510592679435774847930277010206181457708758303209796552344757323604740508924943311943196002294603386791026491780223992289491409601) := by simp only [q11EdgeS005G039082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (635310755311 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G039082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1185066569199 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1185066569199 ≤ (85554941423 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G039082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1185066569199 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (100154139278773818002411461172070847758045788550876864523235736544067890982777388350524175741644063333997338039914823646685 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (118689322226175296743624173799942598950790763486738239703653291124590364442295548008908954579457471527026095049560515381160111079455315 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (85554941423 : Int) * (100328686693009680637577144793086428565431669185052847903933346442281368195375483483207738276195590422955507429219021687132 : Int) * (118689322226175296743624173799942598950790763486738239703653291124590364442295548008908954579457471527026095049560515381160111079455315 : Int) = (8583614913066962810519849915416098851291780379836310549580345786165747906439644708896142052360228733926858232642074719079944892868836 : Int) * 1185066569199 * 100154139278773818002411461172070847758045788550876864523235736544067890982777388350524175741644063333997338039914823646685 := by decide +kernel
  have hBridge21 : (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogH0) = N3.frac (8583614913066962810519849915416098851291780379836310549580345786165747906439644708896142052360228733926858232642074719079944892868836) (118689322226175296743624173799942598950790763486738239703653291124590364442295548008908954579457471527026095049560515381160111079455315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (118689322226175296743624173799942598950790763486738239703653291124590364442295548008908954579457471527026095049560515381160111079455315 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (118689322226175296743624173799942598950790763486738239703653291124590364442295548008908954579457471527026095049560515381160111079455315 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (8583614913066962810519849915416098851291780379836310549580345786165747906439644708896142052360228733926858232642074719079944892868836 : Int) * (118689322226175296743624173799942598950790763486738239703653291124590364442295548008908954579457471527026095049560515381160111079455315 : Int) = (17167229826133925621039699830832197702583560759672621099160691572331495812879289417792284104720457467853716465284149438159889785737672 : Int) * 1 * 118689322226175296743624173799942598950790763486738239703653291124590364442295548008908954579457471527026095049560515381160111079455315 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogH0)) = N3.frac (17167229826133925621039699830832197702583560759672621099160691572331495812879289417792284104720457467853716465284149438159889785737672) (118689322226175296743624173799942598950790763486738239703653291124590364442295548008908954579457471527026095049560515381160111079455315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1185066569199 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (7672077157697900510592679435774847930277010206181457708758303209796552344757323604740508924943311943196002294603386791026491780223992289491409601 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (9091922155903066250973296977078498100949322442742567709366913719138189813979980538499254444339810480083728410477767256847758573511020458254613996439519479599 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (85554941423 : Int) * (153794632751991117541737610901724279911274790687628635696956616630546553175332665561280673992056939075060770477297031060336941193921 : Int) * (9091922155903066250973296977078498100949322442742567709366913719138189813979980538499254444339810480083728410477767256847758573511020458254613996439519479599 : Int) = (13157890796268397347899669058332986977505970354536653817830530115198677989390140850633817480252390989847504018350395243738938582488906838689583 : Int) * 1185066569199 * 7672077157697900510592679435774847930277010206181457708758303209796552344757323604740508924943311943196002294603386791026491780223992289491409601 := by decide +kernel
  have hBridge31 : (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogP6) = N3.frac (13157890796268397347899669058332986977505970354536653817830530115198677989390140850633817480252390989847504018350395243738938582488906838689583) (9091922155903066250973296977078498100949322442742567709366913719138189813979980538499254444339810480083728410477767256847758573511020458254613996439519479599) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1185066569199 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1185066569199 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1404382773433088255501601 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (85554941423 : Int) * (85554941423 : Int) * (1404382773433088255501601 : Int) = (7319648001892961264929 : Int) * 1185066569199 * 1185066569199 := by decide +kernel
  have hBridge36 : (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogY) = N3.frac (7319648001892961264929) (1404382773433088255501601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G039082E2LogY ^ 2) = (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogY) := pow_two q11EdgeS005G039082E2LogY
  have hBridge38 : (q11EdgeS005G039082E2LogY ^ 2) = N3.frac (7319648001892961264929) (1404382773433088255501601) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1404382773433088255501601 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1404382773433088255501601 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1404382773433088255501601 - (7319648001892961264929 : Int) * 1) * (1404382773433088255501601 : Int) = (1397063125431195294236672 : Int) * 1 * 1404382773433088255501601 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G039082E2LogY ^ 2)) = N3.frac (1397063125431195294236672) (1404382773433088255501601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9091922155903066250973296977078498100949322442742567709366913719138189813979980538499254444339810480083728410477767256847758573511020458254613996439519479599 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1404382773433088255501601 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (9044535025342401495628185977416830555757845374029568224931730150602593380017490819120856228207609047470831410925893538008670284262804079601510512037334089728 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1397063125431195294236672 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (13157890796268397347899669058332986977505970354536653817830530115198677989390140850633817480252390989847504018350395243738938582488906838689583 : Int) * 1404382773433088255501601 * (9044535025342401495628185977416830555757845374029568224931730150602593380017490819120856228207609047470831410925893538008670284262804079601510512037334089728 : Int) = (13157890796268397347899669058332986977505970354536653817830530115198677989390140850633817480252390989847504018350395243738938582488906838689583 : Int) * 9091922155903066250973296977078498100949322442742567709366913719138189813979980538499254444339810480083728410477767256847758573511020458254613996439519479599 * (1397063125431195294236672 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogP6) / ((1 : Rat) - (q11EdgeS005G039082E2LogY ^ 2))) = N3.frac (13157890796268397347899669058332986977505970354536653817830530115198677989390140850633817480252390989847504018350395243738938582488906838689583) (9044535025342401495628185977416830555757845374029568224931730150602593380017490819120856228207609047470831410925893538008670284262804079601510512037334089728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (9044535025342401495628185977416830555757845374029568224931730150602593380017490819120856228207609047470831410925893538008670284262804079601510512037334089728 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (4522267512671200747814092988708415277878922687014784112465865075301296690008745409560428114103804523735415705462946769004335142131402039800755256018667044864 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (13157890796268397347899669058332986977505970354536653817830530115198677989390140850633817480252390989847504018350395243738938582488906838689583 : Int) * (4522267512671200747814092988708415277878922687014784112465865075301296690008745409560428114103804523735415705462946769004335142131402039800755256018667044864 : Int) = (13157890796268397347899669058332986977505970354536653817830530115198677989390140850633817480252390989847504018350395243738938582488906838689583 : Int) * 1 * 9044535025342401495628185977416830555757845374029568224931730150602593380017490819120856228207609047470831410925893538008670284262804079601510512037334089728 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogP6) / ((1 : Rat) - (q11EdgeS005G039082E2LogY ^ 2)))) = N3.frac (13157890796268397347899669058332986977505970354536653817830530115198677989390140850633817480252390989847504018350395243738938582488906838689583) (4522267512671200747814092988708415277878922687014784112465865075301296690008745409560428114103804523735415705462946769004335142131402039800755256018667044864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS005G039082E2LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G039082E2LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G039082E2LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G039082E2LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1270621510623 : Int) * 549755813888 - (635310755311 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G039082E2LogUp - q11EdgeS005G039082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1270621510622 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (635310755311 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1270621510622 : Int) = (1 : Int) * 1099511627776 * (635310755311 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G039082E2LogUp - q11EdgeS005G039082E2LogDown) / q11EdgeS005G039082E2LogDown) = N3.frac (1) (1270621510622) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (118689322226175296743624173799942598950790763486738239703653291124590364442295548008908954579457471527026095049560515381160111079455315 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (4522267512671200747814092988708415277878922687014784112465865075301296690008745409560428114103804523735415705462946769004335142131402039800755256018667044864 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (248724713196916041129775114378962840283340747785813126185622579141571317950480997525823546275709248805447863800462072295238432817227112189041539081026687467520 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((17167229826133925621039699830832197702583560759672621099160691572331495812879289417792284104720457467853716465284149438159889785737672 : Int) * 4522267512671200747814092988708415277878922687014784112465865075301296690008745409560428114103804523735415705462946769004335142131402039800755256018667044864 - (13157890796268397347899669058332986977505970354536653817830530115198677989390140850633817480252390989847504018350395243738938582488906838689583 : Int) * 118689322226175296743624173799942598950790763486738239703653291124590364442295548008908954579457471527026095049560515381160111079455315) * (248724713196916041129775114378962840283340747785813126185622579141571317950480997525823546275709248805447863800462072295238432817227112189041539081026687467520 : Int) = (35975555633840722585139722768656139325900828025611187590231689987918578140075038252862703036658799423073836234223418522952037129537501136690857990552383534311 : Int) * 118689322226175296743624173799942598950790763486738239703653291124590364442295548008908954579457471527026095049560515381160111079455315 * 4522267512671200747814092988708415277878922687014784112465865075301296690008745409560428114103804523735415705462946769004335142131402039800755256018667044864 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogP6) / ((1 : Rat) - (q11EdgeS005G039082E2LogY ^ 2))))) = N3.frac (35975555633840722585139722768656139325900828025611187590231689987918578140075038252862703036658799423073836234223418522952037129537501136690857990552383534311) (248724713196916041129775114378962840283340747785813126185622579141571317950480997525823546275709248805447863800462072295238432817227112189041539081026687467520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G039082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (248724713196916041129775114378962840283340747785813126185622579141571317950480997525823546275709248805447863800462072295238432817227112189041539081026687467520 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (23720237083140949357011329114815029171308588770467102640688188470990306658790683510382036807604718094391619091078002194904177934382163256553796680548352000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((35975555633840722585139722768656139325900828025611187590231689987918578140075038252862703036658799423073836234223418522952037129537501136690857990552383534311 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 248724713196916041129775114378962840283340747785813126185622579141571317950480997525823546275709248805447863800462072295238432817227112189041539081026687467520) * (23720237083140949357011329114815029171308588770467102640688188470990306658790683510382036807604718094391619091078002194904177934382163256553796680548352000000000000000000000 : Int) = (36314127255429026868656011934445617371119187873388975751311412974398568903065781418303964279272622125253239986595386333634962905612847603102798663101934144477790058447845943 : Int) * 248724713196916041129775114378962840283340747785813126185622579141571317950480997525823546275709248805447863800462072295238432817227112189041539081026687467520 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogP6) / ((1 : Rat) - (q11EdgeS005G039082E2LogY ^ 2))))) + ((q11EdgeS005G039082E2LogK : Rat) * L2.lo)) = N3.frac (36314127255429026868656011934445617371119187873388975751311412974398568903065781418303964279272622125253239986595386333634962905612847603102798663101934144477790058447845943) (23720237083140949357011329114815029171308588770467102640688188470990306658790683510382036807604718094391619091078002194904177934382163256553796680548352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (118689322226175296743624173799942598950790763486738239703653291124590364442295548008908954579457471527026095049560515381160111079455315 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (4522267512671200747814092988708415277878922687014784112465865075301296690008745409560428114103804523735415705462946769004335142131402039800755256018667044864 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (248724713196916041129775114378962840283340747785813126185622579141571317950480997525823546275709248805447863800462072295238432817227112189041539081026687467520 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((17167229826133925621039699830832197702583560759672621099160691572331495812879289417792284104720457467853716465284149438159889785737672 : Int) * 4522267512671200747814092988708415277878922687014784112465865075301296690008745409560428114103804523735415705462946769004335142131402039800755256018667044864 + (13157890796268397347899669058332986977505970354536653817830530115198677989390140850633817480252390989847504018350395243738938582488906838689583 : Int) * 118689322226175296743624173799942598950790763486738239703653291124590364442295548008908954579457471527026095049560515381160111079455315) * (248724713196916041129775114378962840283340747785813126185622579141571317950480997525823546275709248805447863800462072295238432817227112189041539081026687467520 : Int) = (35975555633842169953127312292364408289497244654178713246970689019838539498387710107441535952152369142996663997232301748394055673014312419934931770304639388441 : Int) * 118689322226175296743624173799942598950790763486738239703653291124590364442295548008908954579457471527026095049560515381160111079455315 * 4522267512671200747814092988708415277878922687014784112465865075301296690008745409560428114103804523735415705462946769004335142131402039800755256018667044864 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogP6) / ((1 : Rat) - (q11EdgeS005G039082E2LogY ^ 2))))) = N3.frac (35975555633842169953127312292364408289497244654178713246970689019838539498387710107441535952152369142996663997232301748394055673014312419934931770304639388441) (248724713196916041129775114378962840283340747785813126185622579141571317950480997525823546275709248805447863800462072295238432817227112189041539081026687467520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (248724713196916041129775114378962840283340747785813126185622579141571317950480997525823546275709248805447863800462072295238432817227112189041539081026687467520 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1270621510622 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (248724713196916041129775114378962840283340747785813126185622579141571317950480997525823546275709248805447863800462072295238432817227112189041539081026687467520 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((35975555633842169953127312292364408289497244654178713246970689019838539498387710107441535952152369142996663997232301748394055673014312419934931770304639388441 : Int) * 1270621510622 + (1 : Int) * 248724713196916041129775114378962840283340747785813126185622579141571317950480997525823546275709248805447863800462072295238432817227112189041539081026687467520) * (248724713196916041129775114378962840283340747785813126185622579141571317950480997525823546275709248805447863800462072295238432817227112189041539081026687467520 : Int) = (35975555634037920387948110557200361360723781681700335100096223100826622551355217055285266124772399303595826598306770199610612439504547678159311099105296632601 : Int) * 248724713196916041129775114378962840283340747785813126185622579141571317950480997525823546275709248805447863800462072295238432817227112189041539081026687467520 * 1270621510622 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogP6) / ((1 : Rat) - (q11EdgeS005G039082E2LogY ^ 2))))) + ((q11EdgeS005G039082E2LogUp - q11EdgeS005G039082E2LogDown) / q11EdgeS005G039082E2LogDown)) = N3.frac (35975555634037920387948110557200361360723781681700335100096223100826622551355217055285266124772399303595826598306770199610612439504547678159311099105296632601) (248724713196916041129775114378962840283340747785813126185622579141571317950480997525823546275709248805447863800462072295238432817227112189041539081026687467520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G039082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (248724713196916041129775114378962840283340747785813126185622579141571317950480997525823546275709248805447863800462072295238432817227112189041539081026687467520 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (23720237083140949357011329114815029171308588770467102640688188470990306658790683510382036807604718094391619091078002194904177934382163256553796680548352000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((35975555634037920387948110557200361360723781681700335100096223100826622551355217055285266124772399303595826598306770199610612439504547678159311099105296632601 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 248724713196916041129775114378962840283340747785813126185622579141571317950480997525823546275709248805447863800462072295238432817227112189041539081026687467520) * (23720237083140949357011329114815029171308588770467102640688188470990306658790683510382036807604718094391619091078002194904177934382163256553796680548352000000000000000000000 : Int) = (36314127255447833116682462779681256382224010402690340000581967956438942768541571819830005856040978627364068143699379766087114303085989338757527550105581693407775398390973897 : Int) * 248724713196916041129775114378962840283340747785813126185622579141571317950480997525823546275709248805447863800462072295238432817227112189041539081026687467520 * 250000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogP6) / ((1 : Rat) - (q11EdgeS005G039082E2LogY ^ 2))))) + ((q11EdgeS005G039082E2LogUp - q11EdgeS005G039082E2LogDown) / q11EdgeS005G039082E2LogDown)) + ((q11EdgeS005G039082E2LogK : Rat) * L2.hi)) = N3.frac (36314127255447833116682462779681256382224010402690340000581967956438942768541571819830005856040978627364068143699379766087114303085989338757527550105581693407775398390973897) (23720237083140949357011329114815029171308588770467102640688188470990306658790683510382036807604718094391619091078002194904177934382163256553796680548352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (23720237083140949357011329114815029171308588770467102640688188470990306658790683510382036807604718094391619091078002194904177934382163256553796680548352000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1683280189398 : Int) * 23720237083140949357011329114815029171308588770467102640688188470990306658790683510382036807604718094391619091078002194904177934382163256553796680548352000000000000000000000 ≤ (36314127255429026868656011934445617371119187873388975751311412974398568903065781418303964279272622125253239986595386333634962905612847603102798663101934144477790058447845943 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (36314127255429026868656011934445617371119187873388975751311412974398568903065781418303964279272622125253239986595386333634962905612847603102798663101934144477790058447845943 : Int) * 1099511627776 < ((1683280189398 : Int)+1) * 23720237083140949357011329114815029171308588770467102640688188470990306658790683510382036807604718094391619091078002194904177934382163256553796680548352000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogP6) / ((1 : Rat) - (q11EdgeS005G039082E2LogY ^ 2))))) + ((q11EdgeS005G039082E2LogK : Rat) * L2.lo))) = N3.frac (1683280189398) 1099511627776 := root129_rdn_cert (1683280189398 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (23720237083140949357011329114815029171308588770467102640688188470990306658790683510382036807604718094391619091078002194904177934382163256553796680548352000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1683280189400 : Int)-1) * 23720237083140949357011329114815029171308588770467102640688188470990306658790683510382036807604718094391619091078002194904177934382163256553796680548352000000000000000000000 < (36314127255447833116682462779681256382224010402690340000581967956438942768541571819830005856040978627364068143699379766087114303085989338757527550105581693407775398390973897 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (36314127255447833116682462779681256382224010402690340000581967956438942768541571819830005856040978627364068143699379766087114303085989338757527550105581693407775398390973897 : Int) * 1099511627776 ≤ (1683280189400 : Int) * 23720237083140949357011329114815029171308588770467102640688188470990306658790683510382036807604718094391619091078002194904177934382163256553796680548352000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogP6) / ((1 : Rat) - (q11EdgeS005G039082E2LogY ^ 2))))) + ((q11EdgeS005G039082E2LogUp - q11EdgeS005G039082E2LogDown) / q11EdgeS005G039082E2LogDown)) + ((q11EdgeS005G039082E2LogK : Rat) * L2.hi))) = N3.frac (1683280189400) 1099511627776 := root129_rup_cert (1683280189400 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G039082E2LogPositive.lo = N3.frac (841640094699) (549755813888) := by simp only [q11EdgeS005G039082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G039082E2LogPositive.hi = N3.frac (210410023675) (137438953472) := by simp only [q11EdgeS005G039082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1683280189398 : Int) * 549755813888 = (841640094699 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogP6) / ((1 : Rat) - (q11EdgeS005G039082E2LogY ^ 2))))) + ((q11EdgeS005G039082E2LogK : Rat) * L2.lo))) = q11EdgeS005G039082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1683280189400 : Int) * 137438953472 = (210410023675 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G039082E2LogY * q11EdgeS005G039082E2LogP6) / ((1 : Rat) - (q11EdgeS005G039082E2LogY ^ 2))))) + ((q11EdgeS005G039082E2LogUp - q11EdgeS005G039082E2LogDown) / q11EdgeS005G039082E2LogDown)) + ((q11EdgeS005G039082E2LogK : Rat) * L2.hi))) = q11EdgeS005G039082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G039082E2LogValue : QI := ⟨((841640094699 : Rat) / 549755813888), ((210410023675 : Rat) / 137438953472)⟩
theorem q11EdgeS005G039082E2LogValue_exact : logI q11EdgeS005G039082E2LogArgument = q11EdgeS005G039082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G039082E2LogArgument q11EdgeS005G039082E2LogK q11EdgeS005G039082E2LogPositive q11EdgeS005G039082E2LogValue q11EdgeS005G039082E2LogK_exact q11EdgeS005G039082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082E2LogArgument = N3.frac (5095893583197589169091640867546497732625143792100801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1102412127017073268393229134119529166632920025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1102412127017073268393229134119529166632920025000000 < (5095893583197589169091640867546497732625143792100801 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G039082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G039082E2LogPositive.lo = N3.frac (841640094699) (549755813888) := by simp only [q11EdgeS005G039082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G039082E2LogPositive.hi = N3.frac (210410023675) (137438953472) := by simp only [q11EdgeS005G039082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G039082E2LogValue.lo = N3.frac (841640094699) (549755813888) := by simp only [q11EdgeS005G039082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G039082E2LogValue.hi = N3.frac (210410023675) (137438953472) := by simp only [q11EdgeS005G039082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (841640094699 : Int) * 549755813888 = (841640094699 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G039082E2LogPositive.lo = q11EdgeS005G039082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (210410023675 : Int) * 137438953472 = (210410023675 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G039082E2LogPositive.hi = q11EdgeS005G039082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G039082E2AtanMagnitude : Rat := ((71379430690724991742029599 : Rat) / 932983100370150000000000)
def q11EdgeS005G039082E2AtanReduced : Rat := ((932983100370150000000000 : Rat) / 71379430690724991742029599)
def q11EdgeS005G039082E2AtanRatio : Rat := ((932983100370150000000000 : Rat) / 71379430690724991742029599)
def q11EdgeS005G039082E2AtanDown : Rat := ((224553873 : Rat) / 17179869184)
def q11EdgeS005G039082E2AtanUp : Rat := ((14371447873 : Rat) / 1099511627776)
def q11EdgeS005G039082E2AtanIndex : Nat := 0
theorem q11EdgeS005G039082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G039082E2AtanArgument = q11EdgeS005G039082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G039082E2AtanArgument = N3.frac (-71379430690724991742029599) (932983100370150000000000) := by simp only [q11EdgeS005G039082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (932983100370150000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-71379430690724991742029599 : Int) * 1 < (0 : Int) * 932983100370150000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G039082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G039082E2AtanArgument) = N3.frac (71379430690724991742029599) (932983100370150000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-71379430690724991742029599) (932983100370150000000000))
  have hBridge8 : q11EdgeS005G039082E2AtanMagnitude = N3.frac (71379430690724991742029599) (932983100370150000000000) := by simp only [q11EdgeS005G039082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (71379430690724991742029599 : Int) * 932983100370150000000000 = (71379430690724991742029599 : Int) * 932983100370150000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G039082E2AtanArgument) = q11EdgeS005G039082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G039082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G039082E2AtanMagnitude = q11EdgeS005G039082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G039082E2AtanMagnitude = N3.frac (71379430690724991742029599) (932983100370150000000000) := by simp only [q11EdgeS005G039082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (932983100370150000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 932983100370150000000000 < (71379430690724991742029599 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G039082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (71379430690724991742029599 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (71379430690724991742029599 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 932983100370150000000000 * (71379430690724991742029599 : Int) = (932983100370150000000000 : Int) * 1 * (71379430690724991742029599 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G039082E2AtanMagnitude) = N3.frac (932983100370150000000000) (71379430690724991742029599) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G039082E2AtanReduced = N3.frac (932983100370150000000000) (71379430690724991742029599) := by simp only [q11EdgeS005G039082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (71379430690724991742029599 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (71379430690724991742029599 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (932983100370150000000000 : Int) * 71379430690724991742029599 = (932983100370150000000000 : Int) * 71379430690724991742029599 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G039082E2AtanMagnitude) = q11EdgeS005G039082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G039082E2AtanIndex_exact : atIdx q11EdgeS005G039082E2AtanReduced = q11EdgeS005G039082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G039082E2AtanReduced = N3.frac (932983100370150000000000) (71379430690724991742029599) := by simp only [q11EdgeS005G039082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (71379430690724991742029599 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (932983100370150000000000 : Int) * 8 < (1 : Int) * 71379430690724991742029599 := by decide +kernel
  have hBridge13 : q11EdgeS005G039082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G039082E2AtanIndex]
theorem q11EdgeS005G039082E2AtanRatio_exact : (q11EdgeS005G039082E2AtanReduced - (q11EdgeS005G039082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G039082E2AtanReduced * ((q11EdgeS005G039082E2AtanIndex : Rat) / 4)) = q11EdgeS005G039082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G039082E2AtanReduced = N3.frac (932983100370150000000000) (71379430690724991742029599) := by simp only [q11EdgeS005G039082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G039082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G039082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G039082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G039082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (71379430690724991742029599 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (71379430690724991742029599 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((932983100370150000000000 : Int) * 1 - (0 : Int) * 71379430690724991742029599) * (71379430690724991742029599 : Int) = (932983100370150000000000 : Int) * 71379430690724991742029599 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G039082E2AtanReduced - ((q11EdgeS005G039082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (932983100370150000000000) (71379430690724991742029599) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (71379430690724991742029599 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (932983100370150000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 71379430690724991742029599 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082E2AtanReduced * ((q11EdgeS005G039082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G039082E2AtanReduced * ((q11EdgeS005G039082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (71379430690724991742029599 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (71379430690724991742029599 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (932983100370150000000000 : Int) * 1 * (71379430690724991742029599 : Int) = (932983100370150000000000 : Int) * 71379430690724991742029599 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G039082E2AtanReduced - ((q11EdgeS005G039082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G039082E2AtanReduced * ((q11EdgeS005G039082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (932983100370150000000000) (71379430690724991742029599) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G039082E2AtanRatio = N3.frac (932983100370150000000000) (71379430690724991742029599) := by simp only [q11EdgeS005G039082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (71379430690724991742029599 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (71379430690724991742029599 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (932983100370150000000000 : Int) * 71379430690724991742029599 = (932983100370150000000000 : Int) * 71379430690724991742029599 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G039082E2AtanReduced - ((q11EdgeS005G039082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G039082E2AtanReduced * ((q11EdgeS005G039082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G039082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G039082E2AtanDown_exact : rdn q11EdgeS005G039082E2AtanRatio = q11EdgeS005G039082E2AtanDown := by
  have hBridge1 : q11EdgeS005G039082E2AtanRatio = N3.frac (932983100370150000000000) (71379430690724991742029599) := by simp only [q11EdgeS005G039082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (71379430690724991742029599 : Nat) := by decide +kernel
  have hInt3 : (14371447872 : Int) * 71379430690724991742029599 ≤ (932983100370150000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (932983100370150000000000 : Int) * 1099511627776 < ((14371447872 : Int)+1) * 71379430690724991742029599 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G039082E2AtanRatio) = N3.frac (14371447872) 1099511627776 := root129_rdn_cert (14371447872 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G039082E2AtanDown = N3.frac (224553873) (17179869184) := by simp only [q11EdgeS005G039082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (14371447872 : Int) * 17179869184 = (224553873 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G039082E2AtanRatio) = q11EdgeS005G039082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G039082E2AtanUp_exact : rup q11EdgeS005G039082E2AtanRatio = q11EdgeS005G039082E2AtanUp := by
  have hBridge1 : q11EdgeS005G039082E2AtanRatio = N3.frac (932983100370150000000000) (71379430690724991742029599) := by simp only [q11EdgeS005G039082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (71379430690724991742029599 : Nat) := by decide +kernel
  have hInt3 : ((14371447873 : Int)-1) * 71379430690724991742029599 < (932983100370150000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (932983100370150000000000 : Int) * 1099511627776 ≤ (14371447873 : Int) * 71379430690724991742029599 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G039082E2AtanRatio) = N3.frac (14371447873) 1099511627776 := root129_rup_cert (14371447873 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G039082E2AtanUp = N3.frac (14371447873) (1099511627776) := by simp only [q11EdgeS005G039082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (14371447873 : Int) * 1099511627776 = (14371447873 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G039082E2AtanRatio) = q11EdgeS005G039082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G039082E2AtanH0 : Rat := ((862252624224799459276486589875314385256080176850216296892568099244383198459406549814750066105755532556797 : Rat) / (385 * 2 ^ 340))
def q11EdgeS005G039082E2AtanH1 : Rat := ((2921292442226430295769450856785882259538225900819577092809388538333533944351403486441 : Rat) / (1155 * 2 ^ 272))
def q11EdgeS005G039082E2AtanH2 : Rat := ((1979506110263240919807675730707438606690747378580067114307880637 : Rat) / (385 * 2 ^ 204))
def q11EdgeS005G039082E2AtanH3 : Rat := ((958107833551503136476340418472724128173511 : Rat) / (77 * 2 ^ 136))
def q11EdgeS005G039082E2AtanH4 : Rat := ((3246173136995967383255 : Rat) / (99 * 2 ^ 68))
def q11EdgeS005G039082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G039082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G039082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G039082E2AtanP1 : Rat := ((50424441879300129 : Rat) / (1 * 2 ^ 68))
def q11EdgeS005G039082E2AtanP2 : Rat := ((2542624338838916725274494859416641 : Rat) / (1 * 2 ^ 136))
def q11EdgeS005G039082E2AtanP3 : Rat := ((128210413194676874057116161597578598817570296046689 : Rat) / (1 * 2 ^ 204))
def q11EdgeS005G039082E2AtanP4 : Rat := ((6464938528456038411180161992362562059674951184287611506270827722881 : Rat) / (1 * 2 ^ 272))
def q11EdgeS005G039082E2AtanP5 : Rat := ((325990917081379612006752564533999943312215889012681067841674053099400460187039551649 : Rat) / (1 * 2 ^ 340))
def q11EdgeS005G039082E2AtanP6 : Rat := ((16437910051549773886722782627450851501377149715206603241899636220783332106329899301914695102067862721 : Rat) / (1 * 2 ^ 408))
theorem q11EdgeS005G039082E2AtanH6_exact : hsum (-q11EdgeS005G039082E2AtanDown ^ 2) 6 0 = q11EdgeS005G039082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G039082E2AtanDown = N3.frac (224553873) (17179869184) := by simp only [q11EdgeS005G039082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (224553873 : Int) * (224553873 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (50424441879300129 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanDown) = N3.frac (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082E2AtanDown ^ 2) = (q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanDown) := pow_two q11EdgeS005G039082E2AtanDown
  have hBridge8 : (q11EdgeS005G039082E2AtanDown ^ 2) = N3.frac (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082E2AtanDown ^ 2)) = N3.frac (-50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G039082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G039082E2AtanH5_exact : hsum (-q11EdgeS005G039082E2AtanDown ^ 2) 5 1 = q11EdgeS005G039082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G039082E2AtanDown = N3.frac (224553873) (17179869184) := by simp only [q11EdgeS005G039082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (224553873 : Int) * (224553873 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (50424441879300129 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanDown) = N3.frac (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082E2AtanDown ^ 2) = (q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanDown) := pow_two q11EdgeS005G039082E2AtanDown
  have hBridge8 : (q11EdgeS005G039082E2AtanDown ^ 2) = N3.frac (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082E2AtanDown ^ 2)) = N3.frac (-50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-50424441879300129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G039082E2AtanDown ^ 2)) * q11EdgeS005G039082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G039082E2AtanDown ^ 2)) * q11EdgeS005G039082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G039082E2AtanDown ^ 2)) * q11EdgeS005G039082E2AtanH6)) = q11EdgeS005G039082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082E2AtanDown ^ 2) 5 0 q11EdgeS005G039082E2AtanH6 q11EdgeS005G039082E2AtanH5 q11EdgeS005G039082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e84533caf2dad2e1 : q11EdgeS005G039082E2AtanH4 = N3.frac (3246173136995967383255) (((99 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS005G039082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082E2AtanH4_exact : hsum (-q11EdgeS005G039082E2AtanDown ^ 2) 4 2 = q11EdgeS005G039082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G039082E2AtanDown = N3.frac (224553873) (17179869184) := by simp only [q11EdgeS005G039082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (224553873 : Int) * (224553873 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (50424441879300129 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanDown) = N3.frac (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082E2AtanDown ^ 2) = (q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanDown) := pow_two q11EdgeS005G039082E2AtanDown
  have hBridge8 : (q11EdgeS005G039082E2AtanDown ^ 2) = N3.frac (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082E2AtanDown ^ 2)) = N3.frac (-50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082E2AtanH4 = N3.frac (3246173136995967383255) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_e84533caf2dad2e1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-50424441879300129 : Int) * (1 : Int) * (((11 * 2 ^ 68 : Nat) : Int) : Int) = (-50424441879300129 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G039082E2AtanDown ^ 2)) * q11EdgeS005G039082E2AtanH5) = N3.frac (-50424441879300129) (((11 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 68 : Nat) : Int) + (-50424441879300129 : Int) * 9) * (((99 * 2 ^ 68 : Nat) : Int) : Int) = (3246173136995967383255 : Int) * 9 * ((11 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G039082E2AtanDown ^ 2)) * q11EdgeS005G039082E2AtanH5)) = N3.frac (3246173136995967383255) (((99 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3246173136995967383255 : Int) * ((99 * 2 ^ 68 : Nat) : Int) = (3246173136995967383255 : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G039082E2AtanDown ^ 2)) * q11EdgeS005G039082E2AtanH5)) = q11EdgeS005G039082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082E2AtanDown ^ 2) 4 1 q11EdgeS005G039082E2AtanH5 q11EdgeS005G039082E2AtanH4 q11EdgeS005G039082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2ce97bc494970d4c : q11EdgeS005G039082E2AtanH3 = N3.frac (958107833551503136476340418472724128173511) (((77 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS005G039082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082E2AtanH3_exact : hsum (-q11EdgeS005G039082E2AtanDown ^ 2) 3 3 = q11EdgeS005G039082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G039082E2AtanDown = N3.frac (224553873) (17179869184) := by simp only [q11EdgeS005G039082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (224553873 : Int) * (224553873 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (50424441879300129 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanDown) = N3.frac (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082E2AtanDown ^ 2) = (q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanDown) := pow_two q11EdgeS005G039082E2AtanDown
  have hBridge8 : (q11EdgeS005G039082E2AtanDown ^ 2) = N3.frac (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082E2AtanDown ^ 2)) = N3.frac (-50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082E2AtanH3 = N3.frac (958107833551503136476340418472724128173511) (((77 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_2ce97bc494970d4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082E2AtanH4 = N3.frac (3246173136995967383255) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_e84533caf2dad2e1
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-50424441879300129 : Int) * (3246173136995967383255 : Int) * (((11 * 2 ^ 136 : Nat) : Int) : Int) = (-18187385408510948074639436447879326655 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082E2AtanDown ^ 2)) * q11EdgeS005G039082E2AtanH4) = N3.frac (-18187385408510948074639436447879326655) (((11 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 136 : Nat) : Int) + (-18187385408510948074639436447879326655 : Int) * 7) * (((77 * 2 ^ 136 : Nat) : Int) : Int) = (958107833551503136476340418472724128173511 : Int) * 7 * ((11 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G039082E2AtanDown ^ 2)) * q11EdgeS005G039082E2AtanH4)) = N3.frac (958107833551503136476340418472724128173511) (((77 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (958107833551503136476340418472724128173511 : Int) * ((77 * 2 ^ 136 : Nat) : Int) = (958107833551503136476340418472724128173511 : Int) * ((77 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G039082E2AtanDown ^ 2)) * q11EdgeS005G039082E2AtanH4)) = q11EdgeS005G039082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082E2AtanDown ^ 2) 3 2 q11EdgeS005G039082E2AtanH4 q11EdgeS005G039082E2AtanH3 q11EdgeS005G039082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_395fcf662568f82f : q11EdgeS005G039082E2AtanH2 = N3.frac (1979506110263240919807675730707438606690747378580067114307880637) (((385 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS005G039082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082E2AtanH2_exact : hsum (-q11EdgeS005G039082E2AtanDown ^ 2) 2 4 = q11EdgeS005G039082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G039082E2AtanDown = N3.frac (224553873) (17179869184) := by simp only [q11EdgeS005G039082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (224553873 : Int) * (224553873 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (50424441879300129 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanDown) = N3.frac (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082E2AtanDown ^ 2) = (q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanDown) := pow_two q11EdgeS005G039082E2AtanDown
  have hBridge8 : (q11EdgeS005G039082E2AtanDown ^ 2) = N3.frac (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082E2AtanDown ^ 2)) = N3.frac (-50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082E2AtanH2 = N3.frac (1979506110263240919807675730707438606690747378580067114307880637) (((385 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_395fcf662568f82f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082E2AtanH3 = N3.frac (958107833551503136476340418472724128173511) (((77 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_2ce97bc494970d4c
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-50424441879300129 : Int) * (958107833551503136476340418472724128173511 : Int) * (((77 * 2 ^ 204 : Nat) : Int) : Int) = (-48312052767019932004313411374743923321341952066731756682919 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((77 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082E2AtanDown ^ 2)) * q11EdgeS005G039082E2AtanH3) = N3.frac (-48312052767019932004313411374743923321341952066731756682919) (((77 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 204 : Nat) : Int) + (-48312052767019932004313411374743923321341952066731756682919 : Int) * 5) * (((385 * 2 ^ 204 : Nat) : Int) : Int) = (1979506110263240919807675730707438606690747378580067114307880637 : Int) * 5 * ((77 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G039082E2AtanDown ^ 2)) * q11EdgeS005G039082E2AtanH3)) = N3.frac (1979506110263240919807675730707438606690747378580067114307880637) (((385 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (1979506110263240919807675730707438606690747378580067114307880637 : Int) * ((385 * 2 ^ 204 : Nat) : Int) = (1979506110263240919807675730707438606690747378580067114307880637 : Int) * ((385 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G039082E2AtanDown ^ 2)) * q11EdgeS005G039082E2AtanH3)) = q11EdgeS005G039082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082E2AtanDown ^ 2) 2 3 q11EdgeS005G039082E2AtanH3 q11EdgeS005G039082E2AtanH2 q11EdgeS005G039082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6ca520d15831aa56 : q11EdgeS005G039082E2AtanH1 = N3.frac (2921292442226430295769450856785882259538225900819577092809388538333533944351403486441) (((1155 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS005G039082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082E2AtanH1_exact : hsum (-q11EdgeS005G039082E2AtanDown ^ 2) 1 5 = q11EdgeS005G039082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G039082E2AtanDown = N3.frac (224553873) (17179869184) := by simp only [q11EdgeS005G039082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (224553873 : Int) * (224553873 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (50424441879300129 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanDown) = N3.frac (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082E2AtanDown ^ 2) = (q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanDown) := pow_two q11EdgeS005G039082E2AtanDown
  have hBridge8 : (q11EdgeS005G039082E2AtanDown ^ 2) = N3.frac (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082E2AtanDown ^ 2)) = N3.frac (-50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082E2AtanH1 = N3.frac (2921292442226430295769450856785882259538225900819577092809388538333533944351403486441) (((1155 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_6ca520d15831aa56
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082E2AtanH2 = N3.frac (1979506110263240919807675730707438606690747378580067114307880637) (((385 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_395fcf662568f82f
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-50424441879300129 : Int) * (1979506110263240919807675730707438606690747378580067114307880637 : Int) * (((385 * 2 ^ 272 : Nat) : Int) : Int) = (-99815490806688264340383840975157051485419824559869691073322833455026106830702173 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((385 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082E2AtanDown ^ 2)) * q11EdgeS005G039082E2AtanH2) = N3.frac (-99815490806688264340383840975157051485419824559869691073322833455026106830702173) (((385 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 272 : Nat) : Int) + (-99815490806688264340383840975157051485419824559869691073322833455026106830702173 : Int) * 3) * (((1155 * 2 ^ 272 : Nat) : Int) : Int) = (2921292442226430295769450856785882259538225900819577092809388538333533944351403486441 : Int) * 3 * ((385 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G039082E2AtanDown ^ 2)) * q11EdgeS005G039082E2AtanH2)) = N3.frac (2921292442226430295769450856785882259538225900819577092809388538333533944351403486441) (((1155 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (2921292442226430295769450856785882259538225900819577092809388538333533944351403486441 : Int) * ((1155 * 2 ^ 272 : Nat) : Int) = (2921292442226430295769450856785882259538225900819577092809388538333533944351403486441 : Int) * ((1155 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G039082E2AtanDown ^ 2)) * q11EdgeS005G039082E2AtanH2)) = q11EdgeS005G039082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082E2AtanDown ^ 2) 1 4 q11EdgeS005G039082E2AtanH2 q11EdgeS005G039082E2AtanH1 q11EdgeS005G039082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ed77690bc710ef78 : q11EdgeS005G039082E2AtanH0 = N3.frac (862252624224799459276486589875314385256080176850216296892568099244383198459406549814750066105755532556797) (((385 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS005G039082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082E2AtanH0_exact : hsum (-q11EdgeS005G039082E2AtanDown ^ 2) 0 6 = q11EdgeS005G039082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G039082E2AtanDown = N3.frac (224553873) (17179869184) := by simp only [q11EdgeS005G039082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (224553873 : Int) * (224553873 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (50424441879300129 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanDown) = N3.frac (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082E2AtanDown ^ 2) = (q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanDown) := pow_two q11EdgeS005G039082E2AtanDown
  have hBridge8 : (q11EdgeS005G039082E2AtanDown ^ 2) = N3.frac (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082E2AtanDown ^ 2)) = N3.frac (-50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082E2AtanH0 = N3.frac (862252624224799459276486589875314385256080176850216296892568099244383198459406549814750066105755532556797) (((385 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_ed77690bc710ef78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082E2AtanH1 = N3.frac (2921292442226430295769450856785882259538225900819577092809388538333533944351403486441) (((1155 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_6ca520d15831aa56
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-50424441879300129 : Int) * (2921292442226430295769450856785882259538225900819577092809388538333533944351403486441 : Int) * (((385 * 2 ^ 340 : Nat) : Int) : Int) = (-49101513655161788128688143536661820753339585123774043927704626676671944955414156887768803813207016963 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1155 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082E2AtanDown ^ 2)) * q11EdgeS005G039082E2AtanH1) = N3.frac (-49101513655161788128688143536661820753339585123774043927704626676671944955414156887768803813207016963) (((385 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 340 : Nat) : Int) + (-49101513655161788128688143536661820753339585123774043927704626676671944955414156887768803813207016963 : Int) * 1) * (((385 * 2 ^ 340 : Nat) : Int) : Int) = (862252624224799459276486589875314385256080176850216296892568099244383198459406549814750066105755532556797 : Int) * 1 * ((385 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G039082E2AtanDown ^ 2)) * q11EdgeS005G039082E2AtanH1)) = N3.frac (862252624224799459276486589875314385256080176850216296892568099244383198459406549814750066105755532556797) (((385 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (862252624224799459276486589875314385256080176850216296892568099244383198459406549814750066105755532556797 : Int) * ((385 * 2 ^ 340 : Nat) : Int) = (862252624224799459276486589875314385256080176850216296892568099244383198459406549814750066105755532556797 : Int) * ((385 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G039082E2AtanDown ^ 2)) * q11EdgeS005G039082E2AtanH1)) = q11EdgeS005G039082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082E2AtanDown ^ 2) 0 5 q11EdgeS005G039082E2AtanH1 q11EdgeS005G039082E2AtanH0 q11EdgeS005G039082E2AtanH1_exact hBridge33
theorem q11EdgeS005G039082E2AtanP0_exact : (q11EdgeS005G039082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G039082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G039082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G039082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f6a7260bea545e89 : q11EdgeS005G039082E2AtanP1 = N3.frac (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS005G039082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082E2AtanP1_exact : (q11EdgeS005G039082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G039082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G039082E2AtanP1 = N3.frac (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_f6a7260bea545e89
  have hBridge2 : q11EdgeS005G039082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082E2AtanDown = N3.frac (224553873) (17179869184) := by simp only [q11EdgeS005G039082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (224553873 : Int) * (224553873 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (50424441879300129 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanDown) = N3.frac (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082E2AtanDown ^ 2) = (q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanDown) := pow_two q11EdgeS005G039082E2AtanDown
  have hBridge10 : (q11EdgeS005G039082E2AtanDown ^ 2) = N3.frac (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (50424441879300129 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (50424441879300129 : Int) * 1 * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082E2AtanP0 * (q11EdgeS005G039082E2AtanDown ^ 2)) = N3.frac (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50424441879300129 : Int) * ((1 * 2 ^ 68 : Nat) : Int) = (50424441879300129 : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082E2AtanP0 * (q11EdgeS005G039082E2AtanDown ^ 2)) = q11EdgeS005G039082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082E2AtanDown ^ 2) 0 q11EdgeS005G039082E2AtanP0 q11EdgeS005G039082E2AtanP1 q11EdgeS005G039082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_921c25479409aa82 : q11EdgeS005G039082E2AtanP2 = N3.frac (2542624338838916725274494859416641) (((1 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS005G039082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082E2AtanP2_exact : (q11EdgeS005G039082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G039082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G039082E2AtanP2 = N3.frac (2542624338838916725274494859416641) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_921c25479409aa82
  have hBridge2 : q11EdgeS005G039082E2AtanP1 = N3.frac (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_f6a7260bea545e89
  have hBridge3 : q11EdgeS005G039082E2AtanDown = N3.frac (224553873) (17179869184) := by simp only [q11EdgeS005G039082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (224553873 : Int) * (224553873 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (50424441879300129 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanDown) = N3.frac (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082E2AtanDown ^ 2) = (q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanDown) := pow_two q11EdgeS005G039082E2AtanDown
  have hBridge10 : (q11EdgeS005G039082E2AtanDown ^ 2) = N3.frac (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50424441879300129 : Int) * (50424441879300129 : Int) * (((1 * 2 ^ 136 : Nat) : Int) : Int) = (2542624338838916725274494859416641 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082E2AtanP1 * (q11EdgeS005G039082E2AtanDown ^ 2)) = N3.frac (2542624338838916725274494859416641) (((1 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2542624338838916725274494859416641 : Int) * ((1 * 2 ^ 136 : Nat) : Int) = (2542624338838916725274494859416641 : Int) * ((1 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082E2AtanP1 * (q11EdgeS005G039082E2AtanDown ^ 2)) = q11EdgeS005G039082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082E2AtanDown ^ 2) 1 q11EdgeS005G039082E2AtanP1 q11EdgeS005G039082E2AtanP2 q11EdgeS005G039082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_524ba369c300d07d : q11EdgeS005G039082E2AtanP3 = N3.frac (128210413194676874057116161597578598817570296046689) (((1 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS005G039082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082E2AtanP3_exact : (q11EdgeS005G039082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G039082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G039082E2AtanP3 = N3.frac (128210413194676874057116161597578598817570296046689) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_524ba369c300d07d
  have hBridge2 : q11EdgeS005G039082E2AtanP2 = N3.frac (2542624338838916725274494859416641) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_921c25479409aa82
  have hBridge3 : q11EdgeS005G039082E2AtanDown = N3.frac (224553873) (17179869184) := by simp only [q11EdgeS005G039082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (224553873 : Int) * (224553873 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (50424441879300129 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanDown) = N3.frac (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082E2AtanDown ^ 2) = (q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanDown) := pow_two q11EdgeS005G039082E2AtanDown
  have hBridge10 : (q11EdgeS005G039082E2AtanDown ^ 2) = N3.frac (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2542624338838916725274494859416641 : Int) * (50424441879300129 : Int) * (((1 * 2 ^ 204 : Nat) : Int) : Int) = (128210413194676874057116161597578598817570296046689 : Int) * ((1 * 2 ^ 136 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082E2AtanP2 * (q11EdgeS005G039082E2AtanDown ^ 2)) = N3.frac (128210413194676874057116161597578598817570296046689) (((1 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (128210413194676874057116161597578598817570296046689 : Int) * ((1 * 2 ^ 204 : Nat) : Int) = (128210413194676874057116161597578598817570296046689 : Int) * ((1 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082E2AtanP2 * (q11EdgeS005G039082E2AtanDown ^ 2)) = q11EdgeS005G039082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082E2AtanDown ^ 2) 2 q11EdgeS005G039082E2AtanP2 q11EdgeS005G039082E2AtanP3 q11EdgeS005G039082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7c479b2c78e6d1c2 : q11EdgeS005G039082E2AtanP4 = N3.frac (6464938528456038411180161992362562059674951184287611506270827722881) (((1 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS005G039082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082E2AtanP4_exact : (q11EdgeS005G039082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G039082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G039082E2AtanP4 = N3.frac (6464938528456038411180161992362562059674951184287611506270827722881) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_7c479b2c78e6d1c2
  have hBridge2 : q11EdgeS005G039082E2AtanP3 = N3.frac (128210413194676874057116161597578598817570296046689) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_524ba369c300d07d
  have hBridge3 : q11EdgeS005G039082E2AtanDown = N3.frac (224553873) (17179869184) := by simp only [q11EdgeS005G039082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (224553873 : Int) * (224553873 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (50424441879300129 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanDown) = N3.frac (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082E2AtanDown ^ 2) = (q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanDown) := pow_two q11EdgeS005G039082E2AtanDown
  have hBridge10 : (q11EdgeS005G039082E2AtanDown ^ 2) = N3.frac (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (128210413194676874057116161597578598817570296046689 : Int) * (50424441879300129 : Int) * (((1 * 2 ^ 272 : Nat) : Int) : Int) = (6464938528456038411180161992362562059674951184287611506270827722881 : Int) * ((1 * 2 ^ 204 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082E2AtanP3 * (q11EdgeS005G039082E2AtanDown ^ 2)) = N3.frac (6464938528456038411180161992362562059674951184287611506270827722881) (((1 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6464938528456038411180161992362562059674951184287611506270827722881 : Int) * ((1 * 2 ^ 272 : Nat) : Int) = (6464938528456038411180161992362562059674951184287611506270827722881 : Int) * ((1 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082E2AtanP3 * (q11EdgeS005G039082E2AtanDown ^ 2)) = q11EdgeS005G039082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082E2AtanDown ^ 2) 3 q11EdgeS005G039082E2AtanP3 q11EdgeS005G039082E2AtanP4 q11EdgeS005G039082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e897876db424151f : q11EdgeS005G039082E2AtanP5 = N3.frac (325990917081379612006752564533999943312215889012681067841674053099400460187039551649) (((1 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS005G039082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082E2AtanP5_exact : (q11EdgeS005G039082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G039082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G039082E2AtanP5 = N3.frac (325990917081379612006752564533999943312215889012681067841674053099400460187039551649) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_e897876db424151f
  have hBridge2 : q11EdgeS005G039082E2AtanP4 = N3.frac (6464938528456038411180161992362562059674951184287611506270827722881) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_7c479b2c78e6d1c2
  have hBridge3 : q11EdgeS005G039082E2AtanDown = N3.frac (224553873) (17179869184) := by simp only [q11EdgeS005G039082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (224553873 : Int) * (224553873 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (50424441879300129 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanDown) = N3.frac (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082E2AtanDown ^ 2) = (q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanDown) := pow_two q11EdgeS005G039082E2AtanDown
  have hBridge10 : (q11EdgeS005G039082E2AtanDown ^ 2) = N3.frac (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6464938528456038411180161992362562059674951184287611506270827722881 : Int) * (50424441879300129 : Int) * (((1 * 2 ^ 340 : Nat) : Int) : Int) = (325990917081379612006752564533999943312215889012681067841674053099400460187039551649 : Int) * ((1 * 2 ^ 272 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082E2AtanP4 * (q11EdgeS005G039082E2AtanDown ^ 2)) = N3.frac (325990917081379612006752564533999943312215889012681067841674053099400460187039551649) (((1 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (325990917081379612006752564533999943312215889012681067841674053099400460187039551649 : Int) * ((1 * 2 ^ 340 : Nat) : Int) = (325990917081379612006752564533999943312215889012681067841674053099400460187039551649 : Int) * ((1 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082E2AtanP4 * (q11EdgeS005G039082E2AtanDown ^ 2)) = q11EdgeS005G039082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082E2AtanDown ^ 2) 4 q11EdgeS005G039082E2AtanP4 q11EdgeS005G039082E2AtanP5 q11EdgeS005G039082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_851ca1a8ff36f7ab : q11EdgeS005G039082E2AtanP6 = N3.frac (16437910051549773886722782627450851501377149715206603241899636220783332106329899301914695102067862721) (((1 * 2 ^ 408 : Nat) : Int)) := by simp only [q11EdgeS005G039082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082E2AtanP6_exact : (q11EdgeS005G039082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G039082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G039082E2AtanP6 = N3.frac (16437910051549773886722782627450851501377149715206603241899636220783332106329899301914695102067862721) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_851ca1a8ff36f7ab
  have hBridge2 : q11EdgeS005G039082E2AtanP5 = N3.frac (325990917081379612006752564533999943312215889012681067841674053099400460187039551649) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_e897876db424151f
  have hBridge3 : q11EdgeS005G039082E2AtanDown = N3.frac (224553873) (17179869184) := by simp only [q11EdgeS005G039082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (224553873 : Int) * (224553873 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (50424441879300129 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanDown) = N3.frac (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082E2AtanDown ^ 2) = (q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanDown) := pow_two q11EdgeS005G039082E2AtanDown
  have hBridge10 : (q11EdgeS005G039082E2AtanDown ^ 2) = N3.frac (50424441879300129) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (325990917081379612006752564533999943312215889012681067841674053099400460187039551649 : Int) * (50424441879300129 : Int) * (((1 * 2 ^ 408 : Nat) : Int) : Int) = (16437910051549773886722782627450851501377149715206603241899636220783332106329899301914695102067862721 : Int) * ((1 * 2 ^ 340 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082E2AtanP5 * (q11EdgeS005G039082E2AtanDown ^ 2)) = N3.frac (16437910051549773886722782627450851501377149715206603241899636220783332106329899301914695102067862721) (((1 * 2 ^ 408 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16437910051549773886722782627450851501377149715206603241899636220783332106329899301914695102067862721 : Int) * ((1 * 2 ^ 408 : Nat) : Int) = (16437910051549773886722782627450851501377149715206603241899636220783332106329899301914695102067862721 : Int) * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082E2AtanP5 * (q11EdgeS005G039082E2AtanDown ^ 2)) = q11EdgeS005G039082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082E2AtanDown ^ 2) 5 q11EdgeS005G039082E2AtanP5 q11EdgeS005G039082E2AtanP6 q11EdgeS005G039082E2AtanP5_exact hBridge19
def q11EdgeS005G039082E2AtanSeries : QI := ⟨((742913298037127008478129959075674212996685146217852121355377634215134211040632501262338456759349535940063652676345899830892250980041263 : Rat) / (5005 * 2 ^ 442)), ((742913298088823651037432711261787612691346918097302406355531461161931744235686186702892431820680143565294049666340284604826437106122193 : Rat) / (5005 * 2 ^ 442))⟩
def q11EdgeS005G039082E2AtanShifted : QI := ⟨((742913298037127008478129959075674212996685146217852121355377634215134211040632501262338456759349535940063652676345899830892250980041263 : Rat) / (5005 * 2 ^ 442)), ((742913298088823651037432711261787612691346918097302406355531461161931744235686186702892431820680143565294049666340284604826437106122193 : Rat) / (5005 * 2 ^ 442))⟩
def q11EdgeS005G039082E2AtanPositive : QI := ⟨((1688820158956329183930441717638164982972745552377659654449284882418055852583361391356581118052902452368234440074982318158848925379601714497145805628467 : Rat) / (95462799072265625 * 2 ^ 442)), ((1688820158957315219140927329558345548096439251526756301864508516653853727684637946448525738837710534328689820887708211970340018423663968515567784401869 : Rat) / (95462799072265625 * 2 ^ 442))⟩
def q11EdgeS005G039082E2AtanValue : QI := ⟨((-428184549163 : Rat) / 274877906944), ((-856369098325 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_3ebd3b824a828b4a : q11EdgeS005G039082E2AtanSeries.lo = N3.frac (742913298037127008478129959075674212996685146217852121355377634215134211040632501262338456759349535940063652676345899830892250980041263) (((5005 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G039082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_275839f3b37f80e0 : q11EdgeS005G039082E2AtanSeries.hi = N3.frac (742913298088823651037432711261787612691346918097302406355531461161931744235686186702892431820680143565294049666340284604826437106122193) (((5005 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G039082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082E2AtanSeries_exact : atser q11EdgeS005G039082E2AtanRatio = q11EdgeS005G039082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G039082E2AtanRatio q11EdgeS005G039082E2AtanDown q11EdgeS005G039082E2AtanUp q11EdgeS005G039082E2AtanH0 q11EdgeS005G039082E2AtanP6 q11EdgeS005G039082E2AtanSeries
    q11EdgeS005G039082E2AtanDown_exact q11EdgeS005G039082E2AtanUp_exact q11EdgeS005G039082E2AtanH0_exact q11EdgeS005G039082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082E2AtanDown = N3.frac (224553873) (17179869184) := by simp only [q11EdgeS005G039082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082E2AtanUp = N3.frac (14371447873) (1099511627776) := by simp only [q11EdgeS005G039082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G039082E2AtanH0 = N3.frac (862252624224799459276486589875314385256080176850216296892568099244383198459406549814750066105755532556797) (((385 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_ed77690bc710ef78
  have hBridge7 : q11EdgeS005G039082E2AtanP6 = N3.frac (16437910051549773886722782627450851501377149715206603241899636220783332106329899301914695102067862721) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_851ca1a8ff36f7ab
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (17179869184 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 17179869184 ≤ (224553873 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G039082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (224553873 : Int) * (862252624224799459276486589875314385256080176850216296892568099244383198459406549814750066105755532556797 : Int) * (((385 * 2 ^ 374 : Nat) : Int) : Int) = (193622166274092341228840841589064432301866900510241010354944031601574620710187374042469559871053432426806358824781 : Int) * 17179869184 * ((385 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanH0) = N3.frac (193622166274092341228840841589064432301866900510241010354944031601574620710187374042469559871053432426806358824781) (((385 * 2 ^ 374 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (224553873 : Int) * (16437910051549773886722782627450851501377149715206603241899636220783332106329899301914695102067862721 : Int) * (((1 * 2 ^ 442 : Nat) : Int) : Int) = (3691196366101131378537864116331204821782103802250489753142919190667980318321626703944941100783468882832868433 : Int) * 17179869184 * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanP6) = N3.frac (3691196366101131378537864116331204821782103802250489753142919190667980318321626703944941100783468882832868433) (((1 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3691196366101131378537864116331204821782103802250489753142919190667980318321626703944941100783468882832868433 : Int) * 1 * (((13 * 2 ^ 442 : Nat) : Int) : Int) = (3691196366101131378537864116331204821782103802250489753142919190667980318321626703944941100783468882832868433 : Int) * ((1 * 2 ^ 442 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanP6) / (13 : Rat)) = N3.frac (3691196366101131378537864116331204821782103802250489753142919190667980318321626703944941100783468882832868433) (((13 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((193622166274092341228840841589064432301866900510241010354944031601574620710187374042469559871053432426806358824781 : Int) * ((13 * 2 ^ 442 : Nat) : Int) - (3691196366101131378537864116331204821782103802250489753142919190667980318321626703944941100783468882832868433 : Int) * ((385 * 2 ^ 374 : Nat) : Int)) * (((5005 * 2 ^ 442 : Nat) : Int) : Int) = (742913298037127008478129959075674212996685146217852121355377634215134211040632501262338456759349535940063652676345899830892250980041263 : Int) * ((385 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanH0) - ((q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanP6) / (13 : Rat))) = N3.frac (742913298037127008478129959075674212996685146217852121355377634215134211040632501262338456759349535940063652676345899830892250980041263) (((5005 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((193622166274092341228840841589064432301866900510241010354944031601574620710187374042469559871053432426806358824781 : Int) * ((13 * 2 ^ 442 : Nat) : Int) + (3691196366101131378537864116331204821782103802250489753142919190667980318321626703944941100783468882832868433 : Int) * ((385 * 2 ^ 374 : Nat) : Int)) * (((5005 * 2 ^ 442 : Nat) : Int) : Int) = (742913298037127008478132801296876110867846620373221696383090406435061943917742421310115271104194643592625690280993503101932032288734673 : Int) * ((385 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanH0) + ((q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanP6) / (13 : Rat))) = N3.frac (742913298037127008478132801296876110867846620373221696383090406435061943917742421310115271104194643592625690280993503101932032288734673) (((5005 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((14371447873 : Int) * 17179869184 - (224553873 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := by decide +kernel
  have hBridge43 : (q11EdgeS005G039082E2AtanUp - q11EdgeS005G039082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((742913298037127008478132801296876110867846620373221696383090406435061943917742421310115271104194643592625690280993503101932032288734673 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 442 : Nat) : Int)) * (((5005 * 2 ^ 442 : Nat) : Int) : Int) = (742913298088823651037432711261787612691346918097302406355531461161931744235686186702892431820680143565294049666340284604826437106122193 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanH0) + ((q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G039082E2AtanUp - q11EdgeS005G039082E2AtanDown)) = N3.frac (742913298088823651037432711261787612691346918097302406355531461161931744235686186702892431820680143565294049666340284604826437106122193) (((5005 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G039082E2AtanSeries.lo = N3.frac (742913298037127008478129959075674212996685146217852121355377634215134211040632501262338456759349535940063652676345899830892250980041263) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_3ebd3b824a828b4a
  have hBridge52 : q11EdgeS005G039082E2AtanSeries.hi = N3.frac (742913298088823651037432711261787612691346918097302406355531461161931744235686186702892431820680143565294049666340284604826437106122193) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_275839f3b37f80e0
  have hInt53 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (742913298037127008478129959075674212996685146217852121355377634215134211040632501262338456759349535940063652676345899830892250980041263 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) = (742913298037127008478129959075674212996685146217852121355377634215134211040632501262338456759349535940063652676345899830892250980041263 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanH0) - ((q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanP6) / (13 : Rat))) = q11EdgeS005G039082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (742913298088823651037432711261787612691346918097302406355531461161931744235686186702892431820680143565294049666340284604826437106122193 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) = (742913298088823651037432711261787612691346918097302406355531461161931744235686186702892431820680143565294049666340284604826437106122193 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanH0) + ((q11EdgeS005G039082E2AtanDown * q11EdgeS005G039082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G039082E2AtanUp - q11EdgeS005G039082E2AtanDown)) = q11EdgeS005G039082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_dc00598040d0f976 : q11EdgeS005G039082E2AtanShifted.lo = N3.frac (742913298037127008478129959075674212996685146217852121355377634215134211040632501262338456759349535940063652676345899830892250980041263) (((5005 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G039082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_87e2d82a13b2ef2a : q11EdgeS005G039082E2AtanShifted.hi = N3.frac (742913298088823651037432711261787612691346918097302406355531461161931744235686186702892431820680143565294049666340284604826437106122193) (((5005 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G039082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082E2AtanShifted_exact : atanS q11EdgeS005G039082E2AtanReduced = q11EdgeS005G039082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G039082E2AtanReduced q11EdgeS005G039082E2AtanRatio q11EdgeS005G039082E2AtanIndex q11EdgeS005G039082E2AtanSeries q11EdgeS005G039082E2AtanShifted
    q11EdgeS005G039082E2AtanIndex_exact q11EdgeS005G039082E2AtanRatio_exact q11EdgeS005G039082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082E2AtanSeries.lo = N3.frac (742913298037127008478129959075674212996685146217852121355377634215134211040632501262338456759349535940063652676345899830892250980041263) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_3ebd3b824a828b4a
  have hBridge5 : q11EdgeS005G039082E2AtanSeries.hi = N3.frac (742913298088823651037432711261787612691346918097302406355531461161931744235686186702892431820680143565294049666340284604826437106122193) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_275839f3b37f80e0
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) + (742913298037127008478129959075674212996685146217852121355377634215134211040632501262338456759349535940063652676345899830892250980041263 : Int) * 1) * (((5005 * 2 ^ 442 : Nat) : Int) : Int) = (742913298037127008478129959075674212996685146217852121355377634215134211040632501262338456759349535940063652676345899830892250980041263 : Int) * 1 * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G039082E2AtanSeries.lo) = N3.frac (742913298037127008478129959075674212996685146217852121355377634215134211040632501262338456759349535940063652676345899830892250980041263) (((5005 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) + (742913298088823651037432711261787612691346918097302406355531461161931744235686186702892431820680143565294049666340284604826437106122193 : Int) * 1) * (((5005 * 2 ^ 442 : Nat) : Int) : Int) = (742913298088823651037432711261787612691346918097302406355531461161931744235686186702892431820680143565294049666340284604826437106122193 : Int) * 1 * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G039082E2AtanSeries.hi) = N3.frac (742913298088823651037432711261787612691346918097302406355531461161931744235686186702892431820680143565294049666340284604826437106122193) (((5005 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G039082E2AtanShifted.lo = N3.frac (742913298037127008478129959075674212996685146217852121355377634215134211040632501262338456759349535940063652676345899830892250980041263) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_dc00598040d0f976
  have hBridge17 : q11EdgeS005G039082E2AtanShifted.hi = N3.frac (742913298088823651037432711261787612691346918097302406355531461161931744235686186702892431820680143565294049666340284604826437106122193) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_87e2d82a13b2ef2a
  have hInt18 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (742913298037127008478129959075674212996685146217852121355377634215134211040632501262338456759349535940063652676345899830892250980041263 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) = (742913298037127008478129959075674212996685146217852121355377634215134211040632501262338456759349535940063652676345899830892250980041263 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G039082E2AtanSeries.lo) = q11EdgeS005G039082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (742913298088823651037432711261787612691346918097302406355531461161931744235686186702892431820680143565294049666340284604826437106122193 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) = (742913298088823651037432711261787612691346918097302406355531461161931744235686186702892431820680143565294049666340284604826437106122193 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G039082E2AtanSeries.hi) = q11EdgeS005G039082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G039082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d2ca8c088129c455 : q11EdgeS005G039082E2AtanPositive.lo = N3.frac (1688820158956329183930441717638164982972745552377659654449284882418055852583361391356581118052902452368234440074982318158848925379601714497145805628467) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G039082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e2c77bbb3e3c3a76 : q11EdgeS005G039082E2AtanPositive.hi = N3.frac (1688820158957315219140927329558345548096439251526756301864508516653853727684637946448525738837710534328689820887708211970340018423663968515567784401869) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G039082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082E2AtanPositive_exact : atanP q11EdgeS005G039082E2AtanMagnitude = q11EdgeS005G039082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G039082E2AtanMagnitude q11EdgeS005G039082E2AtanReduced q11EdgeS005G039082E2AtanShifted q11EdgeS005G039082E2AtanPositive
    q11EdgeS005G039082E2AtanReduced_exact q11EdgeS005G039082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082E2AtanMagnitude = N3.frac (71379430690724991742029599) (932983100370150000000000) := by simp only [q11EdgeS005G039082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (932983100370150000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 932983100370150000000000 < (71379430690724991742029599 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G039082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G039082E2AtanShifted.lo = N3.frac (742913298037127008478129959075674212996685146217852121355377634215134211040632501262338456759349535940063652676345899830892250980041263) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_dc00598040d0f976
  have hBridge24 : q11EdgeS005G039082E2AtanShifted.hi = N3.frac (742913298088823651037432711261787612691346918097302406355531461161931744235686186702892431820680143565294049666340284604826437106122193) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_87e2d82a13b2ef2a
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) - (742913298088823651037432711261787612691346918097302406355531461161931744235686186702892431820680143565294049666340284604826437106122193 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) = (1688820158956329183930441717638164982972745552377659654449284882418055852583361391356581118052902452368234440074982318158848925379601714497145805628467 : Int) * 100000000000000000000 * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G039082E2AtanShifted.hi) = N3.frac (1688820158956329183930441717638164982972745552377659654449284882418055852583361391356581118052902452368234440074982318158848925379601714497145805628467) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) - (742913298037127008478129959075674212996685146217852121355377634215134211040632501262338456759349535940063652676345899830892250980041263 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) = (1688820158957315219140927329558345548096439251526756301864508516653853727684637946448525738837710534328689820887708211970340018423663968515567784401869 : Int) * 200000000000000000000 * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G039082E2AtanShifted.lo) = N3.frac (1688820158957315219140927329558345548096439251526756301864508516653853727684637946448525738837710534328689820887708211970340018423663968515567784401869) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G039082E2AtanPositive.lo = N3.frac (1688820158956329183930441717638164982972745552377659654449284882418055852583361391356581118052902452368234440074982318158848925379601714497145805628467) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_d2ca8c088129c455
  have hBridge46 : q11EdgeS005G039082E2AtanPositive.hi = N3.frac (1688820158957315219140927329558345548096439251526756301864508516653853727684637946448525738837710534328689820887708211970340018423663968515567784401869) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_e2c77bbb3e3c3a76
  have hInt47 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (1688820158956329183930441717638164982972745552377659654449284882418055852583361391356581118052902452368234440074982318158848925379601714497145805628467 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) = (1688820158956329183930441717638164982972745552377659654449284882418055852583361391356581118052902452368234440074982318158848925379601714497145805628467 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G039082E2AtanShifted.hi) = q11EdgeS005G039082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (1688820158957315219140927329558345548096439251526756301864508516653853727684637946448525738837710534328689820887708211970340018423663968515567784401869 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) = (1688820158957315219140927329558345548096439251526756301864508516653853727684637946448525738837710534328689820887708211970340018423663968515567784401869 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G039082E2AtanShifted.lo) = q11EdgeS005G039082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G039082E2AtanValue_exact : atanI q11EdgeS005G039082E2AtanArgument = q11EdgeS005G039082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G039082E2AtanArgument q11EdgeS005G039082E2AtanMagnitude q11EdgeS005G039082E2AtanPositive q11EdgeS005G039082E2AtanValue
    q11EdgeS005G039082E2AtanMagnitude_exact q11EdgeS005G039082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082E2AtanArgument = N3.frac (-71379430690724991742029599) (932983100370150000000000) := by simp only [q11EdgeS005G039082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (932983100370150000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-71379430690724991742029599 : Int) * 1 < (0 : Int) * 932983100370150000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G039082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G039082E2AtanPositive.lo = N3.frac (1688820158956329183930441717638164982972745552377659654449284882418055852583361391356581118052902452368234440074982318158848925379601714497145805628467) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_d2ca8c088129c455
  have hBridge10 : q11EdgeS005G039082E2AtanPositive.hi = N3.frac (1688820158957315219140927329558345548096439251526756301864508516653853727684637946448525738837710534328689820887708211970340018423663968515567784401869) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_e2c77bbb3e3c3a76
  have hBridge11 : (-q11EdgeS005G039082E2AtanPositive.hi) = N3.frac (-1688820158957315219140927329558345548096439251526756301864508516653853727684637946448525738837710534328689820887708211970340018423663968515567784401869) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1688820158957315219140927329558345548096439251526756301864508516653853727684637946448525738837710534328689820887708211970340018423663968515567784401869) (((95462799072265625 * 2 ^ 442 : Nat) : Int)))
  have hInt12 : 0 < ((95462799072265625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt13 : (-1712738196652 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) ≤ (-1688820158957315219140927329558345548096439251526756301864508516653853727684637946448525738837710534328689820887708211970340018423663968515567784401869 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 777489820053970962482671308788221183315649853105175787738751986080148249865045181622765851115998644790245123688489197921675614428850975435193273286656 rfl
  have hInt14 : (-1688820158957315219140927329558345548096439251526756301864508516653853727684637946448525738837710534328689820887708211970340018423663968515567784401869 : Int) * 1099511627776 < ((-1712738196652 : Int)+1) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 306667353311238285344669549933351780410863237696071240286892568683615784944888899886224141270815307426742611535090870594263109001549024564806726713343 rfl
  have hBridge15 : (rdn (-q11EdgeS005G039082E2AtanPositive.hi)) = N3.frac (-1712738196652) 1099511627776 := root129_rdn_cert (-1712738196652 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G039082E2AtanPositive.lo) = N3.frac (-1688820158956329183930441717638164982972745552377659654449284882418055852583361391356581118052902452368234440074982318158848925379601714497145805628467) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (1688820158956329183930441717638164982972745552377659654449284882418055852583361391356581118052902452368234440074982318158848925379601714497145805628467) (((95462799072265625 * 2 ^ 442 : Nat) : Int)))
  have hInt17 : 0 < ((95462799072265625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((-1712738196650 : Int)-1) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) < (-1688820158956329183930441717638164982972745552377659654449284882418055852583361391356581118052902452368234440074982318158848925379601714497145805628467 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 777489826014247660440492593058682156647217681760809801381670894042910159744882444465152666829901712191462708842005736008096698273197947433346146500607 rfl
  have hInt19 : (-1688820158956329183930441717638164982972745552377659654449284882418055852583361391356581118052902452368234440074982318158848925379601714497145805628467 : Int) * 1099511627776 ≤ (-1712738196650 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 306667347350961587386848265662890807079295409040437226643973660720853875065051637043837325556912240025525026381574332507842025157202052566653853499392 rfl
  have hBridge20 : (rup (-q11EdgeS005G039082E2AtanPositive.lo)) = N3.frac (-1712738196650) 1099511627776 := root129_rup_cert (-1712738196650 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G039082E2AtanValue.lo = N3.frac (-428184549163) (274877906944) := by simp only [q11EdgeS005G039082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G039082E2AtanValue.hi = N3.frac (-856369098325) (549755813888) := by simp only [q11EdgeS005G039082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1712738196652 : Int) * 274877906944 = (-428184549163 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G039082E2AtanPositive.hi)) = q11EdgeS005G039082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1712738196650 : Int) * 549755813888 = (-856369098325 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G039082E2AtanPositive.lo)) = q11EdgeS005G039082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G039082E2 : EV := ⟨⟨((506248648955 : Rat) / 1099511627776), ((253124324479 : Rat) / 549755813888)⟩, ⟨((841640094699 : Rat) / 1099511627776), ((210410023675 : Rat) / 274877906944)⟩, ⟨((-428184549163 : Rat) / 274877906944), ((-856369098325 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G039082E2AtU_exact : edge q11EdgeS005G039082E2U q11EdgeS005G039082Y = q11EdgeS005G039082E2 := by
  refine q11Edge082_exact q11EdgeS005G039082E2U q11EdgeS005G039082Y q11EdgeS005G039082E2LogArgument q11EdgeS005G039082E2AtanArgument q11EdgeS005G039082E2LogValue q11EdgeS005G039082E2AtanValue q11EdgeS005G039082E2
    q11EdgeS005G039082E2LogArgument_exact q11EdgeS005G039082E2AtanArgument_exact q11EdgeS005G039082E2LogValue_exact q11EdgeS005G039082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082E2U = N3.frac (-71379430690724991742029599) (33202592173158307014245000) := by simp only [q11EdgeS005G039082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082Y = N3.frac (186596620074030000000) (6640518434631661402849) := by simp only [q11EdgeS005G039082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (33202592173158307014245000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-71379430690724991742029599 : Int) * 1 < (0 : Int) * 33202592173158307014245000 := by decide +kernel
  have hBridge19 : q11EdgeS005G039082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (6640518434631661402849 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 6640518434631661402849 ≤ (186596620074030000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G039082E2LogValue.lo = N3.frac (841640094699) (549755813888) := by simp only [q11EdgeS005G039082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G039082E2LogValue.hi = N3.frac (210410023675) (137438953472) := by simp only [q11EdgeS005G039082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (841640094699 : Int) * (1099511627776 : Int) = (841640094699 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082E2LogValue.lo) = N3.frac (841640094699) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (210410023675 : Int) * (274877906944 : Int) = (210410023675 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082E2LogValue.hi) = N3.frac (210410023675) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G039082E2AtanValue.lo = N3.frac (-428184549163) (274877906944) := by simp only [q11EdgeS005G039082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G039082E2AtanValue.hi = N3.frac (-856369098325) (549755813888) := by simp only [q11EdgeS005G039082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((210410023675 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-64467883269 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082E2LogValue.hi) - (1 : Rat)) = N3.frac (-64467883269) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (9126659041672991850042219592417280000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-71379430690724991742029599 : Int) * (-64467883269 : Int) * (9126659041672991850042219592417280000 : Int) = (4601680805577334808606153149474879131 : Int) * 33202592173158307014245000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082E2LogValue.hi) - (1 : Rat))) = N3.frac (4601680805577334808606153149474879131) (9126659041672991850042219592417280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (14260404752614049765690968113152 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (186596620074030000000 : Int) * (-428184549163 : Int) * (14260404752614049765690968113152 : Int) = (-624201481576079150269819453125 : Int) * 6640518434631661402849 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G039082Y * q11EdgeS005G039082E2AtanValue.lo) = N3.frac (-624201481576079150269819453125) (14260404752614049765690968113152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (9126659041672991850042219592417280000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (14260404752614049765690968113152 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (9126659041672991850042219592417280000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((4601680805577334808606153149474879131 : Int) * 14260404752614049765690968113152 + (-624201481576079150269819453125 : Int) * 9126659041672991850042219592417280000) * (9126659041672991850042219592417280000 : Int) = (4202191857368644152433468699474879131 : Int) * 9126659041672991850042219592417280000 * 14260404752614049765690968113152 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082E2AtanValue.lo)) = N3.frac (4202191857368644152433468699474879131) (9126659041672991850042219592417280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((841640094699 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-257871533077 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082E2LogValue.lo) - (1 : Rat)) = N3.frac (-257871533077) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (36506636166691967400168878369669120000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-71379430690724991742029599 : Int) * (-257871533077 : Int) * (36506636166691967400168878369669120000 : Int) = (18406723222380718665115337589641546123 : Int) * 33202592173158307014245000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082E2LogValue.lo) - (1 : Rat))) = N3.frac (18406723222380718665115337589641546123) (36506636166691967400168878369669120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (2193908423479084579337072017408 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (186596620074030000000 : Int) * (-856369098325 : Int) * (2193908423479084579337072017408 : Int) = (-96030997165438501111177734375 : Int) * 6640518434631661402849 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G039082Y * q11EdgeS005G039082E2AtanValue.hi) = N3.frac (-96030997165438501111177734375) (2193908423479084579337072017408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (36506636166691967400168878369669120000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2193908423479084579337072017408 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (36506636166691967400168878369669120000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((18406723222380718665115337589641546123 : Int) * 2193908423479084579337072017408 + (-96030997165438501111177734375 : Int) * 36506636166691967400168878369669120000) * (36506636166691967400168878369669120000 : Int) = (16808767429547822006625340089641546123 : Int) * 36506636166691967400168878369669120000 * 2193908423479084579337072017408 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082E2AtanValue.hi)) = N3.frac (16808767429547822006625340089641546123) (36506636166691967400168878369669120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (9126659041672991850042219592417280000 : Nat) := by decide +kernel
  have hInt79 : (506248648955 : Int) * 9126659041672991850042219592417280000 ≤ (4202191857368644152433468699474879131 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (4202191857368644152433468699474879131 : Int) * 1099511627776 < ((506248648955 : Int)+1) * 9126659041672991850042219592417280000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082E2AtanValue.lo))) = N3.frac (506248648955) 1099511627776 := root129_rdn_cert (506248648955 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (36506636166691967400168878369669120000 : Nat) := by decide +kernel
  have hInt83 : ((506248648958 : Int)-1) * 36506636166691967400168878369669120000 < (16808767429547822006625340089641546123 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (16808767429547822006625340089641546123 : Int) * 1099511627776 ≤ (506248648958 : Int) * 36506636166691967400168878369669120000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082E2AtanValue.hi))) = N3.frac (506248648958) 1099511627776 := root129_rup_cert (506248648958 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G039082E2.g.lo = N3.frac (506248648955) (1099511627776) := by simp only [q11EdgeS005G039082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (506248648955 : Int) * 1099511627776 = (506248648955 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082E2AtanValue.lo))) = q11EdgeS005G039082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G039082E2.g.hi = N3.frac (253124324479) (549755813888) := by simp only [q11EdgeS005G039082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (506248648958 : Int) * 549755813888 = (253124324479 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082E2AtanValue.hi))) = q11EdgeS005G039082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G039082E2.l.lo = N3.frac (841640094699) (1099511627776) := by simp only [q11EdgeS005G039082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (841640094699 : Int) * 1099511627776 = (841640094699 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082E2LogValue.lo) = q11EdgeS005G039082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G039082E2.l.hi = N3.frac (210410023675) (274877906944) := by simp only [q11EdgeS005G039082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (210410023675 : Int) * 274877906944 = (210410023675 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082E2LogValue.hi) = q11EdgeS005G039082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G039082E2.a.lo = N3.frac (-428184549163) (274877906944) := by simp only [q11EdgeS005G039082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-428184549163 : Int) * 274877906944 = (-428184549163 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G039082E2AtanValue.lo = q11EdgeS005G039082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G039082E2.a.hi = N3.frac (-856369098325) (549755813888) := by simp only [q11EdgeS005G039082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-856369098325 : Int) * 549755813888 = (-856369098325 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G039082E2AtanValue.hi = q11EdgeS005G039082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G039082E2_exact : edge (q11EdgeS005G039082X - 2) q11EdgeS005G039082Y = q11EdgeS005G039082E2 := by
  rw [q11EdgeS005G039082E2U_exact]
  exact q11EdgeS005G039082E2AtU_exact

end Li2Lean.P0.Q11Data
end
