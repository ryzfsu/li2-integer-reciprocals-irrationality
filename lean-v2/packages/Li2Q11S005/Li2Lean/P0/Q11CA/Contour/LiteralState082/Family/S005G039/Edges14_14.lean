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

def q11EdgeS005G039082E0U : Rat := ((-4974246344408377713539599 : Rat) / 33202592173158307014245000)
def q11EdgeS005G039082E0LogArgument : Rat := ((25613584160436406422324642629367942780405341080801 : Rat) / 1102412127017073268393229134119529166632920025000000)
def q11EdgeS005G039082E0AtanArgument : Rat := ((-4974246344408377713539599 : Rat) / 932983100370150000000000)
theorem q11EdgeS005G039082E0U_exact : q11EdgeS005G039082X = q11EdgeS005G039082E0U := by
  have hBridge1 : q11EdgeS005G039082X = N3.frac (-4974246344408377713539599) (33202592173158307014245000) := by simp only [q11EdgeS005G039082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082E0U = N3.frac (-4974246344408377713539599) (33202592173158307014245000) := by simp only [q11EdgeS005G039082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-4974246344408377713539599 : Int) * 33202592173158307014245000 = (-4974246344408377713539599 : Int) * 33202592173158307014245000 := by decide +kernel
  have hBridge6 : q11EdgeS005G039082X = q11EdgeS005G039082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G039082E0LogArgument_exact : q11EdgeS005G039082E0U ^ 2 + q11EdgeS005G039082Y ^ 2 = q11EdgeS005G039082E0LogArgument := by
  have hBridge1 : q11EdgeS005G039082E0U = N3.frac (-4974246344408377713539599) (33202592173158307014245000) := by simp only [q11EdgeS005G039082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-4974246344408377713539599 : Int) * (-4974246344408377713539599 : Int) * (1102412127017073268393229134119529166632920025000000 : Int) = (24743126694860109033257631606867942780405341080801 : Int) * 33202592173158307014245000 * 33202592173158307014245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082E0U * q11EdgeS005G039082E0U) = N3.frac (24743126694860109033257631606867942780405341080801) (1102412127017073268393229134119529166632920025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082E0U ^ 2) = (q11EdgeS005G039082E0U * q11EdgeS005G039082E0U) := pow_two q11EdgeS005G039082E0U
  have hBridge8 : (q11EdgeS005G039082E0U ^ 2) = N3.frac (24743126694860109033257631606867942780405341080801) (1102412127017073268393229134119529166632920025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((24743126694860109033257631606867942780405341080801 : Int) * 44096485080682930735729165364781166665316801 + (34818298623051895562680440900000000000000 : Int) * 1102412127017073268393229134119529166632920025000000) * (1102412127017073268393229134119529166632920025000000 : Int) = (25613584160436406422324642629367942780405341080801 : Int) * 1102412127017073268393229134119529166632920025000000 * 44096485080682930735729165364781166665316801 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G039082E0U ^ 2) + (q11EdgeS005G039082Y ^ 2)) = N3.frac (25613584160436406422324642629367942780405341080801) (1102412127017073268393229134119529166632920025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G039082E0LogArgument = N3.frac (25613584160436406422324642629367942780405341080801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (25613584160436406422324642629367942780405341080801 : Int) * 1102412127017073268393229134119529166632920025000000 = (25613584160436406422324642629367942780405341080801 : Int) * 1102412127017073268393229134119529166632920025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G039082E0U ^ 2) + (q11EdgeS005G039082Y ^ 2)) = q11EdgeS005G039082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G039082E0AtanArgument_exact : q11EdgeS005G039082E0U / q11EdgeS005G039082Y = q11EdgeS005G039082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G039082E0U = N3.frac (-4974246344408377713539599) (33202592173158307014245000) := by simp only [q11EdgeS005G039082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082Y = N3.frac (186596620074030000000) (6640518434631661402849) := by simp only [q11EdgeS005G039082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (186596620074030000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-4974246344408377713539599 : Int) * 6640518434631661402849 * (932983100370150000000000 : Int) = (-4974246344408377713539599 : Int) * 33202592173158307014245000 * (186596620074030000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082E0U / q11EdgeS005G039082Y) = N3.frac (-4974246344408377713539599) (932983100370150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G039082E0AtanArgument = N3.frac (-4974246344408377713539599) (932983100370150000000000) := by simp only [q11EdgeS005G039082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-4974246344408377713539599 : Int) * 932983100370150000000000 = (-4974246344408377713539599 : Int) * 932983100370150000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G039082E0U / q11EdgeS005G039082Y) = q11EdgeS005G039082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G039082E0LogK : Int := -5
def q11EdgeS005G039082E0LogDown : Rat := ((817478194899 : Rat) / 1099511627776)
def q11EdgeS005G039082E0LogUp : Rat := ((204369548725 : Rat) / 274877906944)
def q11EdgeS005G039082E0LogY : Rat := ((-282033432877 : Rat) / 1916989822675)
theorem q11EdgeS005G039082E0LogK_exact : logRed q11EdgeS005G039082E0LogArgument = q11EdgeS005G039082E0LogK := by
  have hBridge1 : q11EdgeS005G039082E0LogArgument = N3.frac (25613584160436406422324642629367942780405341080801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1102412127017073268393229134119529166632920025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-499181652103837145665761206903812846264898724440799 : Int) * 25613584160436406422324642629367942780405341080801 + (11598050261024843790914008617811499258957270037640 : Int) * 1102412127017073268393229134119529166632920025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G039082E0LogArgument.num = (25613584160436406422324642629367942780405341080801 : Int) ∧ q11EdgeS005G039082E0LogArgument.den = (1102412127017073268393229134119529166632920025000000 : Nat) := N3.canonical hInt2 (-499181652103837145665761206903812846264898724440799) (11598050261024843790914008617811499258957270037640) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 164 ≤ 25613584160436406422324642629367942780405341080801 := by decide +kernel
  have hInt6 : (25613584160436406422324642629367942780405341080801 : Nat) < 2 ^ (164 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 25613584160436406422324642629367942780405341080801 = 164 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 169 ≤ 1102412127017073268393229134119529166632920025000000 := by decide +kernel
  have hInt9 : (1102412127017073268393229134119529166632920025000000 : Nat) < 2 ^ (169 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1102412127017073268393229134119529166632920025000000 = 169 := N3.log2 hInt8 hInt9
  have hInt11 : (-5 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 5) = 32 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 32) = N3.frac (1) (32) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-5 : Int) = ((1 : Rat) / 32) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 5 = ((1 : Rat) / 32); rw [hBridge13]
  have hBridge16 : pow2z (-5 : Int) = ((1 : Rat) / 32) := hBridge15
  have hBridge17 : pow2z (-5 : Int) = N3.frac (1) (32) := hBridge16.trans hBridge14
  have hInt18 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (34450378969283539637288410441235286457278750781250 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25613584160436406422324642629367942780405341080801 : Int) * 32 * (34450378969283539637288410441235286457278750781250 : Int) = (25613584160436406422324642629367942780405341080801 : Int) * 1102412127017073268393229134119529166632920025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G039082E0LogArgument / pow2z (-5 : Int)) = N3.frac (25613584160436406422324642629367942780405341080801) (34450378969283539637288410441235286457278750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (34450378969283539637288410441235286457278750781250 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (25613584160436406422324642629367942780405341080801 : Int) * 3 ≤ (4 : Int) * 34450378969283539637288410441235286457278750781250 := by decide +kernel
  have hBridge43 : (q11EdgeS005G039082E0LogArgument / pow2z (-5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (34450378969283539637288410441235286457278750781250 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 34450378969283539637288410441235286457278750781250 ≤ (25613584160436406422324642629367942780405341080801 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G039082E0LogArgument / pow2z (-5 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (164 : Int) - 169 = -5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G039082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G039082E0LogArgument.den : Int) = -5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25613584160436406422324642629367942780405341080801 : Int) - (Nat.log2 1102412127017073268393229134119529166632920025000000 : Int)) = -5
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G039082E0LogArgument (-5) he hBridge43 hBridge47
theorem q11EdgeS005G039082E0LogDown_exact : rdn (q11EdgeS005G039082E0LogArgument / pow2z q11EdgeS005G039082E0LogK) = q11EdgeS005G039082E0LogDown := by
  have hInt1 : (-5 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 5) = 32 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 32) = N3.frac (1) (32) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-5 : Int) = ((1 : Rat) / 32) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 5 = ((1 : Rat) / 32); rw [hBridge3]
  have hBridge6 : pow2z (-5 : Int) = ((1 : Rat) / 32) := hBridge5
  have hBridge7 : pow2z (-5 : Int) = N3.frac (1) (32) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G039082E0LogK = pow2z (-5 : Int) := by simp only [q11EdgeS005G039082E0LogK]
  have hBridge9 : pow2z q11EdgeS005G039082E0LogK = N3.frac (1) (32) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G039082E0LogArgument = N3.frac (25613584160436406422324642629367942780405341080801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (34450378969283539637288410441235286457278750781250 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (25613584160436406422324642629367942780405341080801 : Int) * 32 * (34450378969283539637288410441235286457278750781250 : Int) = (25613584160436406422324642629367942780405341080801 : Int) * 1102412127017073268393229134119529166632920025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G039082E0LogArgument / pow2z q11EdgeS005G039082E0LogK) = N3.frac (25613584160436406422324642629367942780405341080801) (34450378969283539637288410441235286457278750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (34450378969283539637288410441235286457278750781250 : Nat) := by decide +kernel
  have hInt18 : (817478194899 : Int) * 34450378969283539637288410441235286457278750781250 ≤ (25613584160436406422324642629367942780405341080801 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (25613584160436406422324642629367942780405341080801 : Int) * 1099511627776 < ((817478194899 : Int)+1) * 34450378969283539637288410441235286457278750781250 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G039082E0LogArgument / pow2z q11EdgeS005G039082E0LogK)) = N3.frac (817478194899) 1099511627776 := root129_rdn_cert (817478194899 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G039082E0LogDown = N3.frac (817478194899) (1099511627776) := by simp only [q11EdgeS005G039082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (817478194899 : Int) * 1099511627776 = (817478194899 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G039082E0LogArgument / pow2z q11EdgeS005G039082E0LogK)) = q11EdgeS005G039082E0LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G039082E0LogUp_exact : rup (q11EdgeS005G039082E0LogArgument / pow2z q11EdgeS005G039082E0LogK) = q11EdgeS005G039082E0LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (32 : Int) = (1 : Int) * 1 * (32 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (32 : Rat)) = N3.frac (1) (32) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-5 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-5 : Int)).toNat = 5 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 5 = 32 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 5 = 32 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-5 : Int) = ((1 : Rat) / (32 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-5 : Int) = N3.frac (1) (32) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G039082E0LogK = pow2z (-5 : Int) := by simp only [q11EdgeS005G039082E0LogK]
  have hBridge16 : pow2z q11EdgeS005G039082E0LogK = N3.frac (1) (32) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G039082E0LogArgument = N3.frac (25613584160436406422324642629367942780405341080801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1102412127017073268393229134119529166632920025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (34450378969283539637288410441235286457278750781250 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25613584160436406422324642629367942780405341080801 : Int) * 32 * (34450378969283539637288410441235286457278750781250 : Int) = (25613584160436406422324642629367942780405341080801 : Int) * 1102412127017073268393229134119529166632920025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G039082E0LogArgument / pow2z q11EdgeS005G039082E0LogK) = N3.frac (25613584160436406422324642629367942780405341080801) (34450378969283539637288410441235286457278750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (34450378969283539637288410441235286457278750781250 : Nat) := by decide +kernel
  have hInt25 : ((817478194900 : Int)-1) * 34450378969283539637288410441235286457278750781250 < (25613584160436406422324642629367942780405341080801 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (25613584160436406422324642629367942780405341080801 : Int) * 1099511627776 ≤ (817478194900 : Int) * 34450378969283539637288410441235286457278750781250 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G039082E0LogArgument / pow2z q11EdgeS005G039082E0LogK)) = N3.frac (817478194900) 1099511627776 := root129_rup_cert (817478194900 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G039082E0LogUp = N3.frac (204369548725) (274877906944) := by simp only [q11EdgeS005G039082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (817478194900 : Int) * 274877906944 = (204369548725 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G039082E0LogArgument / pow2z q11EdgeS005G039082E0LogK)) = q11EdgeS005G039082E0LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G039082E0LogY_exact : logCoordinate q11EdgeS005G039082E0LogDown = q11EdgeS005G039082E0LogY := by
  have hBridge1 : q11EdgeS005G039082E0LogDown = N3.frac (817478194899) (1099511627776) := by simp only [q11EdgeS005G039082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((817478194899 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-282033432877 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G039082E0LogDown - (1 : Rat)) = N3.frac (-282033432877) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((817478194899 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1916989822675 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G039082E0LogDown + (1 : Rat)) = N3.frac (1916989822675) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1916989822675 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1916989822675 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-282033432877 : Int) * 1099511627776 * (1916989822675 : Int) = (-282033432877 : Int) * 1099511627776 * (1916989822675 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G039082E0LogDown - (1 : Rat)) / (q11EdgeS005G039082E0LogDown + (1 : Rat))) = N3.frac (-282033432877) (1916989822675) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G039082E0LogDown = ((q11EdgeS005G039082E0LogDown - (1 : Rat)) / (q11EdgeS005G039082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G039082E0LogDown = N3.frac (-282033432877) (1916989822675) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G039082E0LogY = N3.frac (-282033432877) (1916989822675) := by simp only [q11EdgeS005G039082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1916989822675 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1916989822675 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-282033432877 : Int) * 1916989822675 = (-282033432877 : Int) * 1916989822675 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G039082E0LogDown = q11EdgeS005G039082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G039082E0LogH0 : Rat := ((66833855707176090818210125613591915541668946281065106728533452498521161794811851728882626747984180161630021005812953195691716 : Rat) / 66348829663630243826750486418419242142602413344090615022532327236224350425422384371862244633616546421686744370555877685546875)
def q11EdgeS005G039082E0LogH1 : Rat := ((6097669360280882823543314965468325071133007005536674694288741988320540717259758847009334404246328929 : Rat) / 18054840339170962575797670673988710928334084167859534597507566876148602761574199504821426239013671875)
def q11EdgeS005G039082E0LogH2 : Rat := ((998068839342957967410776807860164758908277710429138914042689593997527148576 : Rat) / 4913082285332949040963149631510970067636343003234424742826681019397216796875)
def q11EdgeS005G039082E0LogH3 : Rat := ((1359854041708498856148337811192875881743317308156383 : Rat) / 9358634007445656032694339082088349204555793864453125)
def q11EdgeS005G039082E0LogH4 : Rat := ((41139235497978274766186036 : Rat) / 363810148043713266471406875)
def q11EdgeS005G039082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G039082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G039082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G039082E0LogP1 : Rat := ((79542857260385264497129 : Rat) / 3674849980239527944155625)
def q11EdgeS005G039082E0LogP2 : Rat := ((6327066141146024785405103882345828061249242641 : Rat) / 13504522377266458921636852932306420208594219140625)
def q11EdgeS005G039082E0LogP3 : Rat := ((503272918942194856277070855163612502918233015705056710137616968877689 : Rat) / 49627093791241909504678279106171414824609525285196209523501828478759765625)
def q11EdgeS005G039082E0LogP4 : Rat := ((40031765954436448831988170723108479397684053383602474242482515344805474643573220096092654881 : Rat) / 182372124638090531068663340141300110387212971392520551489975422991400027894688883887085113525390625)
def q11EdgeS005G039082E0LogP5 : Rat := ((3184241045194888931363750567022573222228548421484976236886669344291091753523185529692943928085837659800519012336649 : Rat) / 670190198622527715421722085034537799420226397415056717399316436729538893186084690624871157915318650724108528995513916015625)
def q11EdgeS005G039082E0LogP6 : Rat := ((253283630940597034174035278736863468572007026470431244917479322559096764685549856320278839388054811541278708057760027609462822824241980721 : Rat) / 2462848438164721283036265141173342591188884495705104395655871842788982761774606617240046927775021479005968389760365026561840434289038181304931640625)
theorem q11EdgeS005G039082E0LogH6_exact : hsum (q11EdgeS005G039082E0LogY ^ 2) 6 0 = q11EdgeS005G039082E0LogH6 := by
  have hBridge1 : q11EdgeS005G039082E0LogY = N3.frac (-282033432877) (1916989822675) := by simp only [q11EdgeS005G039082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1916989822675 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1916989822675 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3674849980239527944155625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-282033432877 : Int) * (-282033432877 : Int) * (3674849980239527944155625 : Int) = (79542857260385264497129 : Int) * 1916989822675 * 1916989822675 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogY) = N3.frac (79542857260385264497129) (3674849980239527944155625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082E0LogY ^ 2) = (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogY) := pow_two q11EdgeS005G039082E0LogY
  have hBridge8 : (q11EdgeS005G039082E0LogY ^ 2) = N3.frac (79542857260385264497129) (3674849980239527944155625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G039082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G039082E0LogH5_exact : hsum (q11EdgeS005G039082E0LogY ^ 2) 5 1 = q11EdgeS005G039082E0LogH5 := by
  have hBridge1 : q11EdgeS005G039082E0LogY = N3.frac (-282033432877) (1916989822675) := by simp only [q11EdgeS005G039082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1916989822675 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1916989822675 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3674849980239527944155625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-282033432877 : Int) * (-282033432877 : Int) * (3674849980239527944155625 : Int) = (79542857260385264497129 : Int) * 1916989822675 * 1916989822675 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogY) = N3.frac (79542857260385264497129) (3674849980239527944155625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082E0LogY ^ 2) = (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogY) := pow_two q11EdgeS005G039082E0LogY
  have hBridge8 : (q11EdgeS005G039082E0LogY ^ 2) = N3.frac (79542857260385264497129) (3674849980239527944155625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3674849980239527944155625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (79542857260385264497129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3674849980239527944155625 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082E0LogY ^ 2) * q11EdgeS005G039082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G039082E0LogY ^ 2) * q11EdgeS005G039082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G039082E0LogY ^ 2) * q11EdgeS005G039082E0LogH6)) = q11EdgeS005G039082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082E0LogY ^ 2) 5 0 q11EdgeS005G039082E0LogH6 q11EdgeS005G039082E0LogH5 q11EdgeS005G039082E0LogH6_exact hBridge32
theorem q11EdgeS005G039082E0LogH4_exact : hsum (q11EdgeS005G039082E0LogY ^ 2) 4 2 = q11EdgeS005G039082E0LogH4 := by
  have hBridge1 : q11EdgeS005G039082E0LogY = N3.frac (-282033432877) (1916989822675) := by simp only [q11EdgeS005G039082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1916989822675 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1916989822675 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3674849980239527944155625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-282033432877 : Int) * (-282033432877 : Int) * (3674849980239527944155625 : Int) = (79542857260385264497129 : Int) * 1916989822675 * 1916989822675 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogY) = N3.frac (79542857260385264497129) (3674849980239527944155625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082E0LogY ^ 2) = (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogY) := pow_two q11EdgeS005G039082E0LogY
  have hBridge8 : (q11EdgeS005G039082E0LogY ^ 2) = N3.frac (79542857260385264497129) (3674849980239527944155625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082E0LogH4 = N3.frac (41139235497978274766186036) (363810148043713266471406875) := by simp only [q11EdgeS005G039082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3674849980239527944155625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (40423349782634807385711875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (79542857260385264497129 : Int) * (1 : Int) * (40423349782634807385711875 : Int) = (79542857260385264497129 : Int) * 3674849980239527944155625 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082E0LogY ^ 2) * q11EdgeS005G039082E0LogH5) = N3.frac (79542857260385264497129) (40423349782634807385711875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (40423349782634807385711875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (363810148043713266471406875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 40423349782634807385711875 + (79542857260385264497129 : Int) * 9) * (363810148043713266471406875 : Int) = (41139235497978274766186036 : Int) * 9 * 40423349782634807385711875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G039082E0LogY ^ 2) * q11EdgeS005G039082E0LogH5)) = N3.frac (41139235497978274766186036) (363810148043713266471406875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (363810148043713266471406875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (363810148043713266471406875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (41139235497978274766186036 : Int) * 363810148043713266471406875 = (41139235497978274766186036 : Int) * 363810148043713266471406875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G039082E0LogY ^ 2) * q11EdgeS005G039082E0LogH5)) = q11EdgeS005G039082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082E0LogY ^ 2) 4 1 q11EdgeS005G039082E0LogH5 q11EdgeS005G039082E0LogH4 q11EdgeS005G039082E0LogH5_exact hBridge32
theorem q11EdgeS005G039082E0LogH3_exact : hsum (q11EdgeS005G039082E0LogY ^ 2) 3 3 = q11EdgeS005G039082E0LogH3 := by
  have hBridge1 : q11EdgeS005G039082E0LogY = N3.frac (-282033432877) (1916989822675) := by simp only [q11EdgeS005G039082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1916989822675 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1916989822675 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3674849980239527944155625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-282033432877 : Int) * (-282033432877 : Int) * (3674849980239527944155625 : Int) = (79542857260385264497129 : Int) * 1916989822675 * 1916989822675 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogY) = N3.frac (79542857260385264497129) (3674849980239527944155625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082E0LogY ^ 2) = (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogY) := pow_two q11EdgeS005G039082E0LogY
  have hBridge8 : (q11EdgeS005G039082E0LogY ^ 2) = N3.frac (79542857260385264497129) (3674849980239527944155625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082E0LogH3 = N3.frac (1359854041708498856148337811192875881743317308156383) (9358634007445656032694339082088349204555793864453125) := by simp only [q11EdgeS005G039082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082E0LogH4 = N3.frac (41139235497978274766186036) (363810148043713266471406875) := by simp only [q11EdgeS005G039082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3674849980239527944155625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (363810148043713266471406875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1336947715349379433242048440298335600650827694921875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (79542857260385264497129 : Int) * (41139235497978274766186036 : Int) * (1336947715349379433242048440298335600650827694921875 : Int) = (3272332337017060415184195842077183013212801890644 : Int) * 3674849980239527944155625 * 363810148043713266471406875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082E0LogY ^ 2) * q11EdgeS005G039082E0LogH4) = N3.frac (3272332337017060415184195842077183013212801890644) (1336947715349379433242048440298335600650827694921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1336947715349379433242048440298335600650827694921875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9358634007445656032694339082088349204555793864453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1336947715349379433242048440298335600650827694921875 + (3272332337017060415184195842077183013212801890644 : Int) * 7) * (9358634007445656032694339082088349204555793864453125 : Int) = (1359854041708498856148337811192875881743317308156383 : Int) * 7 * 1336947715349379433242048440298335600650827694921875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G039082E0LogY ^ 2) * q11EdgeS005G039082E0LogH4)) = N3.frac (1359854041708498856148337811192875881743317308156383) (9358634007445656032694339082088349204555793864453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9358634007445656032694339082088349204555793864453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9358634007445656032694339082088349204555793864453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1359854041708498856148337811192875881743317308156383 : Int) * 9358634007445656032694339082088349204555793864453125 = (1359854041708498856148337811192875881743317308156383 : Int) * 9358634007445656032694339082088349204555793864453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G039082E0LogY ^ 2) * q11EdgeS005G039082E0LogH4)) = q11EdgeS005G039082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082E0LogY ^ 2) 3 2 q11EdgeS005G039082E0LogH4 q11EdgeS005G039082E0LogH3 q11EdgeS005G039082E0LogH4_exact hBridge32
theorem q11EdgeS005G039082E0LogH2_exact : hsum (q11EdgeS005G039082E0LogY ^ 2) 2 4 = q11EdgeS005G039082E0LogH2 := by
  have hBridge1 : q11EdgeS005G039082E0LogY = N3.frac (-282033432877) (1916989822675) := by simp only [q11EdgeS005G039082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1916989822675 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1916989822675 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3674849980239527944155625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-282033432877 : Int) * (-282033432877 : Int) * (3674849980239527944155625 : Int) = (79542857260385264497129 : Int) * 1916989822675 * 1916989822675 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogY) = N3.frac (79542857260385264497129) (3674849980239527944155625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082E0LogY ^ 2) = (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogY) := pow_two q11EdgeS005G039082E0LogY
  have hBridge8 : (q11EdgeS005G039082E0LogY ^ 2) = N3.frac (79542857260385264497129) (3674849980239527944155625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082E0LogH2 = N3.frac (998068839342957967410776807860164758908277710429138914042689593997527148576) (4913082285332949040963149631510970067636343003234424742826681019397216796875) := by simp only [q11EdgeS005G039082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082E0LogH3 = N3.frac (1359854041708498856148337811192875881743317308156383) (9358634007445656032694339082088349204555793864453125) := by simp only [q11EdgeS005G039082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3674849980239527944155625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9358634007445656032694339082088349204555793864453125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4913082285332949040963149631510970067636343003234424742826681019397216796875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (79542857260385264497129 : Int) * (1359854041708498856148337811192875881743317308156383 : Int) * (4913082285332949040963149631510970067636343003234424742826681019397216796875 : Int) = (15452382276368159218146881557970745381009109782253965477353390118083789201 : Int) * 3674849980239527944155625 * 9358634007445656032694339082088349204555793864453125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082E0LogY ^ 2) * q11EdgeS005G039082E0LogH3) = N3.frac (15452382276368159218146881557970745381009109782253965477353390118083789201) (4913082285332949040963149631510970067636343003234424742826681019397216796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4913082285332949040963149631510970067636343003234424742826681019397216796875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4913082285332949040963149631510970067636343003234424742826681019397216796875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4913082285332949040963149631510970067636343003234424742826681019397216796875 + (15452382276368159218146881557970745381009109782253965477353390118083789201 : Int) * 5) * (4913082285332949040963149631510970067636343003234424742826681019397216796875 : Int) = (998068839342957967410776807860164758908277710429138914042689593997527148576 : Int) * 5 * 4913082285332949040963149631510970067636343003234424742826681019397216796875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G039082E0LogY ^ 2) * q11EdgeS005G039082E0LogH3)) = N3.frac (998068839342957967410776807860164758908277710429138914042689593997527148576) (4913082285332949040963149631510970067636343003234424742826681019397216796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4913082285332949040963149631510970067636343003234424742826681019397216796875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4913082285332949040963149631510970067636343003234424742826681019397216796875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (998068839342957967410776807860164758908277710429138914042689593997527148576 : Int) * 4913082285332949040963149631510970067636343003234424742826681019397216796875 = (998068839342957967410776807860164758908277710429138914042689593997527148576 : Int) * 4913082285332949040963149631510970067636343003234424742826681019397216796875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G039082E0LogY ^ 2) * q11EdgeS005G039082E0LogH3)) = q11EdgeS005G039082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082E0LogY ^ 2) 2 3 q11EdgeS005G039082E0LogH3 q11EdgeS005G039082E0LogH2 q11EdgeS005G039082E0LogH3_exact hBridge32
theorem q11EdgeS005G039082E0LogH1_exact : hsum (q11EdgeS005G039082E0LogY ^ 2) 1 5 = q11EdgeS005G039082E0LogH1 := by
  have hBridge1 : q11EdgeS005G039082E0LogY = N3.frac (-282033432877) (1916989822675) := by simp only [q11EdgeS005G039082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1916989822675 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1916989822675 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3674849980239527944155625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-282033432877 : Int) * (-282033432877 : Int) * (3674849980239527944155625 : Int) = (79542857260385264497129 : Int) * 1916989822675 * 1916989822675 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogY) = N3.frac (79542857260385264497129) (3674849980239527944155625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082E0LogY ^ 2) = (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogY) := pow_two q11EdgeS005G039082E0LogY
  have hBridge8 : (q11EdgeS005G039082E0LogY ^ 2) = N3.frac (79542857260385264497129) (3674849980239527944155625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082E0LogH1 = N3.frac (6097669360280882823543314965468325071133007005536674694288741988320540717259758847009334404246328929) (18054840339170962575797670673988710928334084167859534597507566876148602761574199504821426239013671875) := by simp only [q11EdgeS005G039082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082E0LogH2 = N3.frac (998068839342957967410776807860164758908277710429138914042689593997527148576) (4913082285332949040963149631510970067636343003234424742826681019397216796875) := by simp only [q11EdgeS005G039082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3674849980239527944155625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4913082285332949040963149631510970067636343003234424742826681019397216796875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (18054840339170962575797670673988710928334084167859534597507566876148602761574199504821426239013671875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (79542857260385264497129 : Int) * (998068839342957967410776807860164758908277710429138914042689593997527148576 : Int) * (18054840339170962575797670673988710928334084167859534597507566876148602761574199504821426239013671875 : Int) = (79389247223895298277424740805421428354978949583496495119553029604339796735025678735525657908438304 : Int) * 3674849980239527944155625 * 4913082285332949040963149631510970067636343003234424742826681019397216796875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082E0LogY ^ 2) * q11EdgeS005G039082E0LogH2) = N3.frac (79389247223895298277424740805421428354978949583496495119553029604339796735025678735525657908438304) (18054840339170962575797670673988710928334084167859534597507566876148602761574199504821426239013671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18054840339170962575797670673988710928334084167859534597507566876148602761574199504821426239013671875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (18054840339170962575797670673988710928334084167859534597507566876148602761574199504821426239013671875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 18054840339170962575797670673988710928334084167859534597507566876148602761574199504821426239013671875 + (79389247223895298277424740805421428354978949583496495119553029604339796735025678735525657908438304 : Int) * 3) * (18054840339170962575797670673988710928334084167859534597507566876148602761574199504821426239013671875 : Int) = (6097669360280882823543314965468325071133007005536674694288741988320540717259758847009334404246328929 : Int) * 3 * 18054840339170962575797670673988710928334084167859534597507566876148602761574199504821426239013671875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G039082E0LogY ^ 2) * q11EdgeS005G039082E0LogH2)) = N3.frac (6097669360280882823543314965468325071133007005536674694288741988320540717259758847009334404246328929) (18054840339170962575797670673988710928334084167859534597507566876148602761574199504821426239013671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18054840339170962575797670673988710928334084167859534597507566876148602761574199504821426239013671875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18054840339170962575797670673988710928334084167859534597507566876148602761574199504821426239013671875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6097669360280882823543314965468325071133007005536674694288741988320540717259758847009334404246328929 : Int) * 18054840339170962575797670673988710928334084167859534597507566876148602761574199504821426239013671875 = (6097669360280882823543314965468325071133007005536674694288741988320540717259758847009334404246328929 : Int) * 18054840339170962575797670673988710928334084167859534597507566876148602761574199504821426239013671875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G039082E0LogY ^ 2) * q11EdgeS005G039082E0LogH2)) = q11EdgeS005G039082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082E0LogY ^ 2) 1 4 q11EdgeS005G039082E0LogH2 q11EdgeS005G039082E0LogH1 q11EdgeS005G039082E0LogH2_exact hBridge32
theorem q11EdgeS005G039082E0LogH0_exact : hsum (q11EdgeS005G039082E0LogY ^ 2) 0 6 = q11EdgeS005G039082E0LogH0 := by
  have hBridge1 : q11EdgeS005G039082E0LogY = N3.frac (-282033432877) (1916989822675) := by simp only [q11EdgeS005G039082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1916989822675 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1916989822675 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3674849980239527944155625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-282033432877 : Int) * (-282033432877 : Int) * (3674849980239527944155625 : Int) = (79542857260385264497129 : Int) * 1916989822675 * 1916989822675 := by decide +kernel
  have hBridge6 : (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogY) = N3.frac (79542857260385264497129) (3674849980239527944155625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082E0LogY ^ 2) = (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogY) := pow_two q11EdgeS005G039082E0LogY
  have hBridge8 : (q11EdgeS005G039082E0LogY ^ 2) = N3.frac (79542857260385264497129) (3674849980239527944155625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G039082E0LogH0 = N3.frac (66833855707176090818210125613591915541668946281065106728533452498521161794811851728882626747984180161630021005812953195691716) (66348829663630243826750486418419242142602413344090615022532327236224350425422384371862244633616546421686744370555877685546875) := by simp only [q11EdgeS005G039082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G039082E0LogH1 = N3.frac (6097669360280882823543314965468325071133007005536674694288741988320540717259758847009334404246328929) (18054840339170962575797670673988710928334084167859534597507566876148602761574199504821426239013671875) := by simp only [q11EdgeS005G039082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3674849980239527944155625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18054840339170962575797670673988710928334084167859534597507566876148602761574199504821426239013671875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (66348829663630243826750486418419242142602413344090615022532327236224350425422384371862244633616546421686744370555877685546875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (79542857260385264497129 : Int) * (6097669360280882823543314965468325071133007005536674694288741988320540717259758847009334404246328929 : Int) * (66348829663630243826750486418419242142602413344090615022532327236224350425422384371862244633616546421686744370555877685546875 : Int) = (485026043545846991459639195172673399066532936974491706001125262296811369389467357020382114367633739943276635257075510144841 : Int) * 3674849980239527944155625 * 18054840339170962575797670673988710928334084167859534597507566876148602761574199504821426239013671875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G039082E0LogY ^ 2) * q11EdgeS005G039082E0LogH1) = N3.frac (485026043545846991459639195172673399066532936974491706001125262296811369389467357020382114367633739943276635257075510144841) (66348829663630243826750486418419242142602413344090615022532327236224350425422384371862244633616546421686744370555877685546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (66348829663630243826750486418419242142602413344090615022532327236224350425422384371862244633616546421686744370555877685546875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (66348829663630243826750486418419242142602413344090615022532327236224350425422384371862244633616546421686744370555877685546875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 66348829663630243826750486418419242142602413344090615022532327236224350425422384371862244633616546421686744370555877685546875 + (485026043545846991459639195172673399066532936974491706001125262296811369389467357020382114367633739943276635257075510144841 : Int) * 1) * (66348829663630243826750486418419242142602413344090615022532327236224350425422384371862244633616546421686744370555877685546875 : Int) = (66833855707176090818210125613591915541668946281065106728533452498521161794811851728882626747984180161630021005812953195691716 : Int) * 1 * 66348829663630243826750486418419242142602413344090615022532327236224350425422384371862244633616546421686744370555877685546875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G039082E0LogY ^ 2) * q11EdgeS005G039082E0LogH1)) = N3.frac (66833855707176090818210125613591915541668946281065106728533452498521161794811851728882626747984180161630021005812953195691716) (66348829663630243826750486418419242142602413344090615022532327236224350425422384371862244633616546421686744370555877685546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66348829663630243826750486418419242142602413344090615022532327236224350425422384371862244633616546421686744370555877685546875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (66348829663630243826750486418419242142602413344090615022532327236224350425422384371862244633616546421686744370555877685546875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (66833855707176090818210125613591915541668946281065106728533452498521161794811851728882626747984180161630021005812953195691716 : Int) * 66348829663630243826750486418419242142602413344090615022532327236224350425422384371862244633616546421686744370555877685546875 = (66833855707176090818210125613591915541668946281065106728533452498521161794811851728882626747984180161630021005812953195691716 : Int) * 66348829663630243826750486418419242142602413344090615022532327236224350425422384371862244633616546421686744370555877685546875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G039082E0LogY ^ 2) * q11EdgeS005G039082E0LogH1)) = q11EdgeS005G039082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G039082E0LogY ^ 2) 0 5 q11EdgeS005G039082E0LogH1 q11EdgeS005G039082E0LogH0 q11EdgeS005G039082E0LogH1_exact hBridge32
theorem q11EdgeS005G039082E0LogP0_exact : (q11EdgeS005G039082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G039082E0LogP0 := by
  have hBridge1 : q11EdgeS005G039082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G039082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G039082E0LogP1_exact : (q11EdgeS005G039082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G039082E0LogP1 := by
  have hBridge1 : q11EdgeS005G039082E0LogP1 = N3.frac (79542857260385264497129) (3674849980239527944155625) := by simp only [q11EdgeS005G039082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082E0LogY = N3.frac (-282033432877) (1916989822675) := by simp only [q11EdgeS005G039082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1916989822675 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1916989822675 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3674849980239527944155625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-282033432877 : Int) * (-282033432877 : Int) * (3674849980239527944155625 : Int) = (79542857260385264497129 : Int) * 1916989822675 * 1916989822675 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogY) = N3.frac (79542857260385264497129) (3674849980239527944155625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082E0LogY ^ 2) = (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogY) := pow_two q11EdgeS005G039082E0LogY
  have hBridge10 : (q11EdgeS005G039082E0LogY ^ 2) = N3.frac (79542857260385264497129) (3674849980239527944155625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3674849980239527944155625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3674849980239527944155625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (79542857260385264497129 : Int) * (3674849980239527944155625 : Int) = (79542857260385264497129 : Int) * 1 * 3674849980239527944155625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082E0LogP0 * (q11EdgeS005G039082E0LogY ^ 2)) = N3.frac (79542857260385264497129) (3674849980239527944155625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3674849980239527944155625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3674849980239527944155625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (79542857260385264497129 : Int) * 3674849980239527944155625 = (79542857260385264497129 : Int) * 3674849980239527944155625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082E0LogP0 * (q11EdgeS005G039082E0LogY ^ 2)) = q11EdgeS005G039082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082E0LogY ^ 2) 0 q11EdgeS005G039082E0LogP0 q11EdgeS005G039082E0LogP1 q11EdgeS005G039082E0LogP0_exact hBridge19
theorem q11EdgeS005G039082E0LogP2_exact : (q11EdgeS005G039082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G039082E0LogP2 := by
  have hBridge1 : q11EdgeS005G039082E0LogP2 = N3.frac (6327066141146024785405103882345828061249242641) (13504522377266458921636852932306420208594219140625) := by simp only [q11EdgeS005G039082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082E0LogP1 = N3.frac (79542857260385264497129) (3674849980239527944155625) := by simp only [q11EdgeS005G039082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082E0LogY = N3.frac (-282033432877) (1916989822675) := by simp only [q11EdgeS005G039082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1916989822675 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1916989822675 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3674849980239527944155625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-282033432877 : Int) * (-282033432877 : Int) * (3674849980239527944155625 : Int) = (79542857260385264497129 : Int) * 1916989822675 * 1916989822675 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogY) = N3.frac (79542857260385264497129) (3674849980239527944155625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082E0LogY ^ 2) = (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogY) := pow_two q11EdgeS005G039082E0LogY
  have hBridge10 : (q11EdgeS005G039082E0LogY ^ 2) = N3.frac (79542857260385264497129) (3674849980239527944155625) := hBridge9.trans hBridge8
  have hInt11 : (3674849980239527944155625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3674849980239527944155625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13504522377266458921636852932306420208594219140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (79542857260385264497129 : Int) * (79542857260385264497129 : Int) * (13504522377266458921636852932306420208594219140625 : Int) = (6327066141146024785405103882345828061249242641 : Int) * 3674849980239527944155625 * 3674849980239527944155625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082E0LogP1 * (q11EdgeS005G039082E0LogY ^ 2)) = N3.frac (6327066141146024785405103882345828061249242641) (13504522377266458921636852932306420208594219140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13504522377266458921636852932306420208594219140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13504522377266458921636852932306420208594219140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6327066141146024785405103882345828061249242641 : Int) * 13504522377266458921636852932306420208594219140625 = (6327066141146024785405103882345828061249242641 : Int) * 13504522377266458921636852932306420208594219140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082E0LogP1 * (q11EdgeS005G039082E0LogY ^ 2)) = q11EdgeS005G039082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082E0LogY ^ 2) 1 q11EdgeS005G039082E0LogP1 q11EdgeS005G039082E0LogP2 q11EdgeS005G039082E0LogP1_exact hBridge19
theorem q11EdgeS005G039082E0LogP3_exact : (q11EdgeS005G039082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G039082E0LogP3 := by
  have hBridge1 : q11EdgeS005G039082E0LogP3 = N3.frac (503272918942194856277070855163612502918233015705056710137616968877689) (49627093791241909504678279106171414824609525285196209523501828478759765625) := by simp only [q11EdgeS005G039082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082E0LogP2 = N3.frac (6327066141146024785405103882345828061249242641) (13504522377266458921636852932306420208594219140625) := by simp only [q11EdgeS005G039082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082E0LogY = N3.frac (-282033432877) (1916989822675) := by simp only [q11EdgeS005G039082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1916989822675 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1916989822675 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3674849980239527944155625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-282033432877 : Int) * (-282033432877 : Int) * (3674849980239527944155625 : Int) = (79542857260385264497129 : Int) * 1916989822675 * 1916989822675 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogY) = N3.frac (79542857260385264497129) (3674849980239527944155625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082E0LogY ^ 2) = (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogY) := pow_two q11EdgeS005G039082E0LogY
  have hBridge10 : (q11EdgeS005G039082E0LogY ^ 2) = N3.frac (79542857260385264497129) (3674849980239527944155625) := hBridge9.trans hBridge8
  have hInt11 : (13504522377266458921636852932306420208594219140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3674849980239527944155625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (49627093791241909504678279106171414824609525285196209523501828478759765625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6327066141146024785405103882345828061249242641 : Int) * (79542857260385264497129 : Int) * (49627093791241909504678279106171414824609525285196209523501828478759765625 : Int) = (503272918942194856277070855163612502918233015705056710137616968877689 : Int) * 13504522377266458921636852932306420208594219140625 * 3674849980239527944155625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082E0LogP2 * (q11EdgeS005G039082E0LogY ^ 2)) = N3.frac (503272918942194856277070855163612502918233015705056710137616968877689) (49627093791241909504678279106171414824609525285196209523501828478759765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49627093791241909504678279106171414824609525285196209523501828478759765625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (49627093791241909504678279106171414824609525285196209523501828478759765625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (503272918942194856277070855163612502918233015705056710137616968877689 : Int) * 49627093791241909504678279106171414824609525285196209523501828478759765625 = (503272918942194856277070855163612502918233015705056710137616968877689 : Int) * 49627093791241909504678279106171414824609525285196209523501828478759765625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082E0LogP2 * (q11EdgeS005G039082E0LogY ^ 2)) = q11EdgeS005G039082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082E0LogY ^ 2) 2 q11EdgeS005G039082E0LogP2 q11EdgeS005G039082E0LogP3 q11EdgeS005G039082E0LogP2_exact hBridge19
theorem q11EdgeS005G039082E0LogP4_exact : (q11EdgeS005G039082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G039082E0LogP4 := by
  have hBridge1 : q11EdgeS005G039082E0LogP4 = N3.frac (40031765954436448831988170723108479397684053383602474242482515344805474643573220096092654881) (182372124638090531068663340141300110387212971392520551489975422991400027894688883887085113525390625) := by simp only [q11EdgeS005G039082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082E0LogP3 = N3.frac (503272918942194856277070855163612502918233015705056710137616968877689) (49627093791241909504678279106171414824609525285196209523501828478759765625) := by simp only [q11EdgeS005G039082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082E0LogY = N3.frac (-282033432877) (1916989822675) := by simp only [q11EdgeS005G039082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1916989822675 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1916989822675 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3674849980239527944155625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-282033432877 : Int) * (-282033432877 : Int) * (3674849980239527944155625 : Int) = (79542857260385264497129 : Int) * 1916989822675 * 1916989822675 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogY) = N3.frac (79542857260385264497129) (3674849980239527944155625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082E0LogY ^ 2) = (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogY) := pow_two q11EdgeS005G039082E0LogY
  have hBridge10 : (q11EdgeS005G039082E0LogY ^ 2) = N3.frac (79542857260385264497129) (3674849980239527944155625) := hBridge9.trans hBridge8
  have hInt11 : (49627093791241909504678279106171414824609525285196209523501828478759765625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3674849980239527944155625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (182372124638090531068663340141300110387212971392520551489975422991400027894688883887085113525390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (503272918942194856277070855163612502918233015705056710137616968877689 : Int) * (79542857260385264497129 : Int) * (182372124638090531068663340141300110387212971392520551489975422991400027894688883887085113525390625 : Int) = (40031765954436448831988170723108479397684053383602474242482515344805474643573220096092654881 : Int) * 49627093791241909504678279106171414824609525285196209523501828478759765625 * 3674849980239527944155625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082E0LogP3 * (q11EdgeS005G039082E0LogY ^ 2)) = N3.frac (40031765954436448831988170723108479397684053383602474242482515344805474643573220096092654881) (182372124638090531068663340141300110387212971392520551489975422991400027894688883887085113525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (182372124638090531068663340141300110387212971392520551489975422991400027894688883887085113525390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (182372124638090531068663340141300110387212971392520551489975422991400027894688883887085113525390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (40031765954436448831988170723108479397684053383602474242482515344805474643573220096092654881 : Int) * 182372124638090531068663340141300110387212971392520551489975422991400027894688883887085113525390625 = (40031765954436448831988170723108479397684053383602474242482515344805474643573220096092654881 : Int) * 182372124638090531068663340141300110387212971392520551489975422991400027894688883887085113525390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082E0LogP3 * (q11EdgeS005G039082E0LogY ^ 2)) = q11EdgeS005G039082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082E0LogY ^ 2) 3 q11EdgeS005G039082E0LogP3 q11EdgeS005G039082E0LogP4 q11EdgeS005G039082E0LogP3_exact hBridge19
theorem q11EdgeS005G039082E0LogP5_exact : (q11EdgeS005G039082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G039082E0LogP5 := by
  have hBridge1 : q11EdgeS005G039082E0LogP5 = N3.frac (3184241045194888931363750567022573222228548421484976236886669344291091753523185529692943928085837659800519012336649) (670190198622527715421722085034537799420226397415056717399316436729538893186084690624871157915318650724108528995513916015625) := by simp only [q11EdgeS005G039082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082E0LogP4 = N3.frac (40031765954436448831988170723108479397684053383602474242482515344805474643573220096092654881) (182372124638090531068663340141300110387212971392520551489975422991400027894688883887085113525390625) := by simp only [q11EdgeS005G039082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082E0LogY = N3.frac (-282033432877) (1916989822675) := by simp only [q11EdgeS005G039082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1916989822675 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1916989822675 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3674849980239527944155625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-282033432877 : Int) * (-282033432877 : Int) * (3674849980239527944155625 : Int) = (79542857260385264497129 : Int) * 1916989822675 * 1916989822675 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogY) = N3.frac (79542857260385264497129) (3674849980239527944155625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082E0LogY ^ 2) = (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogY) := pow_two q11EdgeS005G039082E0LogY
  have hBridge10 : (q11EdgeS005G039082E0LogY ^ 2) = N3.frac (79542857260385264497129) (3674849980239527944155625) := hBridge9.trans hBridge8
  have hInt11 : (182372124638090531068663340141300110387212971392520551489975422991400027894688883887085113525390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3674849980239527944155625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (670190198622527715421722085034537799420226397415056717399316436729538893186084690624871157915318650724108528995513916015625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (40031765954436448831988170723108479397684053383602474242482515344805474643573220096092654881 : Int) * (79542857260385264497129 : Int) * (670190198622527715421722085034537799420226397415056717399316436729538893186084690624871157915318650724108528995513916015625 : Int) = (3184241045194888931363750567022573222228548421484976236886669344291091753523185529692943928085837659800519012336649 : Int) * 182372124638090531068663340141300110387212971392520551489975422991400027894688883887085113525390625 * 3674849980239527944155625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082E0LogP4 * (q11EdgeS005G039082E0LogY ^ 2)) = N3.frac (3184241045194888931363750567022573222228548421484976236886669344291091753523185529692943928085837659800519012336649) (670190198622527715421722085034537799420226397415056717399316436729538893186084690624871157915318650724108528995513916015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (670190198622527715421722085034537799420226397415056717399316436729538893186084690624871157915318650724108528995513916015625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (670190198622527715421722085034537799420226397415056717399316436729538893186084690624871157915318650724108528995513916015625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3184241045194888931363750567022573222228548421484976236886669344291091753523185529692943928085837659800519012336649 : Int) * 670190198622527715421722085034537799420226397415056717399316436729538893186084690624871157915318650724108528995513916015625 = (3184241045194888931363750567022573222228548421484976236886669344291091753523185529692943928085837659800519012336649 : Int) * 670190198622527715421722085034537799420226397415056717399316436729538893186084690624871157915318650724108528995513916015625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082E0LogP4 * (q11EdgeS005G039082E0LogY ^ 2)) = q11EdgeS005G039082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082E0LogY ^ 2) 4 q11EdgeS005G039082E0LogP4 q11EdgeS005G039082E0LogP5 q11EdgeS005G039082E0LogP4_exact hBridge19
theorem q11EdgeS005G039082E0LogP6_exact : (q11EdgeS005G039082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G039082E0LogP6 := by
  have hBridge1 : q11EdgeS005G039082E0LogP6 = N3.frac (253283630940597034174035278736863468572007026470431244917479322559096764685549856320278839388054811541278708057760027609462822824241980721) (2462848438164721283036265141173342591188884495705104395655871842788982761774606617240046927775021479005968389760365026561840434289038181304931640625) := by simp only [q11EdgeS005G039082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082E0LogP5 = N3.frac (3184241045194888931363750567022573222228548421484976236886669344291091753523185529692943928085837659800519012336649) (670190198622527715421722085034537799420226397415056717399316436729538893186084690624871157915318650724108528995513916015625) := by simp only [q11EdgeS005G039082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082E0LogY = N3.frac (-282033432877) (1916989822675) := by simp only [q11EdgeS005G039082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1916989822675 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1916989822675 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3674849980239527944155625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-282033432877 : Int) * (-282033432877 : Int) * (3674849980239527944155625 : Int) = (79542857260385264497129 : Int) * 1916989822675 * 1916989822675 := by decide +kernel
  have hBridge8 : (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogY) = N3.frac (79542857260385264497129) (3674849980239527944155625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082E0LogY ^ 2) = (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogY) := pow_two q11EdgeS005G039082E0LogY
  have hBridge10 : (q11EdgeS005G039082E0LogY ^ 2) = N3.frac (79542857260385264497129) (3674849980239527944155625) := hBridge9.trans hBridge8
  have hInt11 : (670190198622527715421722085034537799420226397415056717399316436729538893186084690624871157915318650724108528995513916015625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3674849980239527944155625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2462848438164721283036265141173342591188884495705104395655871842788982761774606617240046927775021479005968389760365026561840434289038181304931640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3184241045194888931363750567022573222228548421484976236886669344291091753523185529692943928085837659800519012336649 : Int) * (79542857260385264497129 : Int) * (2462848438164721283036265141173342591188884495705104395655871842788982761774606617240046927775021479005968389760365026561840434289038181304931640625 : Int) = (253283630940597034174035278736863468572007026470431244917479322559096764685549856320278839388054811541278708057760027609462822824241980721 : Int) * 670190198622527715421722085034537799420226397415056717399316436729538893186084690624871157915318650724108528995513916015625 * 3674849980239527944155625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G039082E0LogP5 * (q11EdgeS005G039082E0LogY ^ 2)) = N3.frac (253283630940597034174035278736863468572007026470431244917479322559096764685549856320278839388054811541278708057760027609462822824241980721) (2462848438164721283036265141173342591188884495705104395655871842788982761774606617240046927775021479005968389760365026561840434289038181304931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2462848438164721283036265141173342591188884495705104395655871842788982761774606617240046927775021479005968389760365026561840434289038181304931640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2462848438164721283036265141173342591188884495705104395655871842788982761774606617240046927775021479005968389760365026561840434289038181304931640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (253283630940597034174035278736863468572007026470431244917479322559096764685549856320278839388054811541278708057760027609462822824241980721 : Int) * 2462848438164721283036265141173342591188884495705104395655871842788982761774606617240046927775021479005968389760365026561840434289038181304931640625 = (253283630940597034174035278736863468572007026470431244917479322559096764685549856320278839388054811541278708057760027609462822824241980721 : Int) * 2462848438164721283036265141173342591188884495705104395655871842788982761774606617240046927775021479005968389760365026561840434289038181304931640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G039082E0LogP5 * (q11EdgeS005G039082E0LogY ^ 2)) = q11EdgeS005G039082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082E0LogY ^ 2) 5 q11EdgeS005G039082E0LogP5 q11EdgeS005G039082E0LogP6 q11EdgeS005G039082E0LogP5_exact hBridge19
def q11EdgeS005G039082E0LogPositive : QI := ⟨((-4136509043359 : Rat) / 1099511627776), ((-4136509043289 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G039082E0LogPositive_exact : logPos q11EdgeS005G039082E0LogArgument q11EdgeS005G039082E0LogK = q11EdgeS005G039082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G039082E0LogArgument q11EdgeS005G039082E0LogK q11EdgeS005G039082E0LogDown q11EdgeS005G039082E0LogUp q11EdgeS005G039082E0LogY q11EdgeS005G039082E0LogH0 q11EdgeS005G039082E0LogP6 q11EdgeS005G039082E0LogPositive
    q11EdgeS005G039082E0LogDown_exact q11EdgeS005G039082E0LogUp_exact q11EdgeS005G039082E0LogY_exact q11EdgeS005G039082E0LogH0_exact q11EdgeS005G039082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082E0LogDown = N3.frac (817478194899) (1099511627776) := by simp only [q11EdgeS005G039082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082E0LogUp = N3.frac (204369548725) (274877906944) := by simp only [q11EdgeS005G039082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G039082E0LogY = N3.frac (-282033432877) (1916989822675) := by simp only [q11EdgeS005G039082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G039082E0LogH0 = N3.frac (66833855707176090818210125613591915541668946281065106728533452498521161794811851728882626747984180161630021005812953195691716) (66348829663630243826750486418419242142602413344090615022532327236224350425422384371862244633616546421686744370555877685546875) := by simp only [q11EdgeS005G039082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G039082E0LogP6 = N3.frac (253283630940597034174035278736863468572007026470431244917479322559096764685549856320278839388054811541278708057760027609462822824241980721) (2462848438164721283036265141173342591188884495705104395655871842788982761774606617240046927775021479005968389760365026561840434289038181304931640625) := by simp only [q11EdgeS005G039082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (817478194899 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G039082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1916989822675 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-282033432877 : Int) * 1 < (0 : Int) * 1916989822675 := by decide +kernel
  have hBridge16 : q11EdgeS005G039082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G039082E0LogY) = N3.frac (282033432877) (1916989822675) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-282033432877) (1916989822675))
  have hInt18 : (1916989822675 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (66348829663630243826750486418419242142602413344090615022532327236224350425422384371862244633616546421686744370555877685546875 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (127190031211576321010209428380715498848755287419515321851175937118024790358547517428991895599724053668855177865309966455595493316650390625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-282033432877 : Int) * (66833855707176090818210125613591915541668946281065106728533452498521161794811851728882626747984180161630021005812953195691716 : Int) * (127190031211576321010209428380715498848755287419515321851175937118024790358547517428991895599724053668855177865309966455595493316650390625 : Int) = (-18849381757500951376996921471522713950791141857516094554588680535890736026821125231421894713139041070672955540251047561934262230070946932 : Int) * 1916989822675 * 66348829663630243826750486418419242142602413344090615022532327236224350425422384371862244633616546421686744370555877685546875 := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogH0) = N3.frac (-18849381757500951376996921471522713950791141857516094554588680535890736026821125231421894713139041070672955540251047561934262230070946932) (127190031211576321010209428380715498848755287419515321851175937118024790358547517428991895599724053668855177865309966455595493316650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (127190031211576321010209428380715498848755287419515321851175937118024790358547517428991895599724053668855177865309966455595493316650390625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (127190031211576321010209428380715498848755287419515321851175937118024790358547517428991895599724053668855177865309966455595493316650390625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-18849381757500951376996921471522713950791141857516094554588680535890736026821125231421894713139041070672955540251047561934262230070946932 : Int) * (127190031211576321010209428380715498848755287419515321851175937118024790358547517428991895599724053668855177865309966455595493316650390625 : Int) = (-37698763515001902753993842943045427901582283715032189109177361071781472053642250462843789426278082141345911080502095123868524460141893864 : Int) * 1 * 127190031211576321010209428380715498848755287419515321851175937118024790358547517428991895599724053668855177865309966455595493316650390625 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogH0)) = N3.frac (-37698763515001902753993842943045427901582283715032189109177361071781472053642250462843789426278082141345911080502095123868524460141893864) (127190031211576321010209428380715498848755287419515321851175937118024790358547517428991895599724053668855177865309966455595493316650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1916989822675 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2462848438164721283036265141173342591188884495705104395655871842788982761774606617240046927775021479005968389760365026561840434289038181304931640625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4721255390752789754808488398572169855320204706852784874520712804230577541937934907500879157984116957333967578753377438012054159049388292876045405864715576171875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (282033432877 : Int) * (253283630940597034174035278736863468572007026470431244917479322559096764685549856320278839388054811541278708057760027609462822824241980721 : Int) * (4721255390752789754808488398572169855320204706852784874520712804230577541937934907500879157984116957333967578753377438012054159049388292876045405864715576171875 : Int) = (71434451925727714012028053921863168409016542741220732738677451923006449248689889414342356262474420446424113423757541785767099811027794238081681564317 : Int) * 1916989822675 * 2462848438164721283036265141173342591188884495705104395655871842788982761774606617240046927775021479005968389760365026561840434289038181304931640625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G039082E0LogY) * q11EdgeS005G039082E0LogP6) = N3.frac (71434451925727714012028053921863168409016542741220732738677451923006449248689889414342356262474420446424113423757541785767099811027794238081681564317) (4721255390752789754808488398572169855320204706852784874520712804230577541937934907500879157984116957333967578753377438012054159049388292876045405864715576171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1916989822675 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1916989822675 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3674849980239527944155625 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-282033432877 : Int) * (-282033432877 : Int) * (3674849980239527944155625 : Int) = (79542857260385264497129 : Int) * 1916989822675 * 1916989822675 := by decide +kernel
  have hBridge37 : (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogY) = N3.frac (79542857260385264497129) (3674849980239527944155625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G039082E0LogY ^ 2) = (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogY) := pow_two q11EdgeS005G039082E0LogY
  have hBridge39 : (q11EdgeS005G039082E0LogY ^ 2) = N3.frac (79542857260385264497129) (3674849980239527944155625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3674849980239527944155625 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3674849980239527944155625 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3674849980239527944155625 - (79542857260385264497129 : Int) * 1) * (3674849980239527944155625 : Int) = (3595307122979142679658496 : Int) * 1 * 3674849980239527944155625 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G039082E0LogY ^ 2)) = N3.frac (3595307122979142679658496) (3674849980239527944155625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4721255390752789754808488398572169855320204706852784874520712804230577541937934907500879157984116957333967578753377438012054159049388292876045405864715576171875 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3674849980239527944155625 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (4619062880675957815766815900286201692953575342677977166756810723827954455519526316125516471173058326808775953743678861597688230270541496320000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3595307122979142679658496 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (71434451925727714012028053921863168409016542741220732738677451923006449248689889414342356262474420446424113423757541785767099811027794238081681564317 : Int) * 3674849980239527944155625 * (4619062880675957815766815900286201692953575342677977166756810723827954455519526316125516471173058326808775953743678861597688230270541496320000000000000000000000 : Int) = (71434451925727714012028053921863168409016542741220732738677451923006449248689889414342356262474420446424113423757541785767099811027794238081681564317 : Int) * 4721255390752789754808488398572169855320204706852784874520712804230577541937934907500879157984116957333967578753377438012054159049388292876045405864715576171875 * (3595307122979142679658496 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G039082E0LogY) * q11EdgeS005G039082E0LogP6) / ((1 : Rat) - (q11EdgeS005G039082E0LogY ^ 2))) = N3.frac (71434451925727714012028053921863168409016542741220732738677451923006449248689889414342356262474420446424113423757541785767099811027794238081681564317) (4619062880675957815766815900286201692953575342677977166756810723827954455519526316125516471173058326808775953743678861597688230270541496320000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (4619062880675957815766815900286201692953575342677977166756810723827954455519526316125516471173058326808775953743678861597688230270541496320000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2309531440337978907883407950143100846476787671338988583378405361913977227759763158062758235586529163404387976871839430798844115135270748160000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (71434451925727714012028053921863168409016542741220732738677451923006449248689889414342356262474420446424113423757541785767099811027794238081681564317 : Int) * (2309531440337978907883407950143100846476787671338988583378405361913977227759763158062758235586529163404387976871839430798844115135270748160000000000000000000000 : Int) = (71434451925727714012028053921863168409016542741220732738677451923006449248689889414342356262474420446424113423757541785767099811027794238081681564317 : Int) * 1 * 4619062880675957815766815900286201692953575342677977166756810723827954455519526316125516471173058326808775953743678861597688230270541496320000000000000000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G039082E0LogY) * q11EdgeS005G039082E0LogP6) / ((1 : Rat) - (q11EdgeS005G039082E0LogY ^ 2)))) = N3.frac (71434451925727714012028053921863168409016542741220732738677451923006449248689889414342356262474420446424113423757541785767099811027794238081681564317) (2309531440337978907883407950143100846476787671338988583378405361913977227759763158062758235586529163404387976871839430798844115135270748160000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-5 : Rat) = N3.frac (-5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-5 : Int)
  have hBridge61 : (q11EdgeS005G039082E0LogK : Rat) = (-5 : Rat) := by simp only [q11EdgeS005G039082E0LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS005G039082E0LogK : Rat) = N3.frac (-5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-5 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G039082E0LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((204369548725 : Int) * 1099511627776 - (817478194899 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G039082E0LogUp - q11EdgeS005G039082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (817478194899 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (817478194899 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (817478194899 : Int) = (1 : Int) * 1099511627776 * (817478194899 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G039082E0LogUp - q11EdgeS005G039082E0LogDown) / q11EdgeS005G039082E0LogDown) = N3.frac (1) (817478194899) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (127190031211576321010209428380715498848755287419515321851175937118024790358547517428991895599724053668855177865309966455595493316650390625 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2309531440337978907883407950143100846476787671338988583378405361913977227759763158062758235586529163404387976871839430798844115135270748160000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (15242907506230660792030492470944465586746798630837324650297475388632249703214436843214204354871092478468960647354140243272371159892786937856000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-37698763515001902753993842943045427901582283715032189109177361071781472053642250462843789426278082141345911080502095123868524460141893864 : Int) * 2309531440337978907883407950143100846476787671338988583378405361913977227759763158062758235586529163404387976871839430798844115135270748160000000000000000000000 - (71434451925727714012028053921863168409016542741220732738677451923006449248689889414342356262474420446424113423757541785767099811027794238081681564317 : Int) * 127190031211576321010209428380715498848755287419515321851175937118024790358547517428991895599724053668855177865309966455595493316650390625) * (15242907506230660792030492470944465586746798630837324650297475388632249703214436843214204354871092478468960647354140243272371159892786937856000000000000000000000 : Int) = (-4517954433571219487472348986129330808842596045051513037779764153920266546282350116196712921633957817113015944353525880382543153477500447225269774272546371586777 : Int) * 127190031211576321010209428380715498848755287419515321851175937118024790358547517428991895599724053668855177865309966455595493316650390625 * 2309531440337978907883407950143100846476787671338988583378405361913977227759763158062758235586529163404387976871839430798844115135270748160000000000000000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082E0LogY) * q11EdgeS005G039082E0LogP6) / ((1 : Rat) - (q11EdgeS005G039082E0LogY ^ 2))))) = N3.frac (-4517954433571219487472348986129330808842596045051513037779764153920266546282350116196712921633957817113015944353525880382543153477500447225269774272546371586777) (15242907506230660792030492470944465586746798630837324650297475388632249703214436843214204354871092478468960647354140243272371159892786937856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G039082E0LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (15242907506230660792030492470944465586746798630837324650297475388632249703214436843214204354871092478468960647354140243272371159892786937856000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (15242907506230660792030492470944465586746798630837324650297475388632249703214436843214204354871092478468960647354140243272371159892786937856000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-4517954433571219487472348986129330808842596045051513037779764153920266546282350116196712921633957817113015944353525880382543153477500447225269774272546371586777 : Int) * 100000000000000000000 + (-346573590279972654709 : Int) * 15242907506230660792030492470944465586746798630837324650297475388632249703214436843214204354871092478468960647354140243272371159892786937856000000000000000000000) * (15242907506230660792030492470944465586746798630837324650297475388632249703214436843214204354871092478468960647354140243272371159892786937856000000000000000000000 : Int) = (-57345846240970267075166271237721847374815131058343221535096392826340198751636593581406084881138026947667754662375983098084231568155140598687408672793179659225817 : Int) * 15242907506230660792030492470944465586746798630837324650297475388632249703214436843214204354871092478468960647354140243272371159892786937856000000000000000000000 * 100000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082E0LogY) * q11EdgeS005G039082E0LogP6) / ((1 : Rat) - (q11EdgeS005G039082E0LogY ^ 2))))) + ((q11EdgeS005G039082E0LogK : Rat) * L2.hi)) = N3.frac (-57345846240970267075166271237721847374815131058343221535096392826340198751636593581406084881138026947667754662375983098084231568155140598687408672793179659225817) (15242907506230660792030492470944465586746798630837324650297475388632249703214436843214204354871092478468960647354140243272371159892786937856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (127190031211576321010209428380715498848755287419515321851175937118024790358547517428991895599724053668855177865309966455595493316650390625 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2309531440337978907883407950143100846476787671338988583378405361913977227759763158062758235586529163404387976871839430798844115135270748160000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (76214537531153303960152462354722327933733993154186623251487376943161248516072184216071021774355462392344803236770701216361855799463934689280000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-37698763515001902753993842943045427901582283715032189109177361071781472053642250462843789426278082141345911080502095123868524460141893864 : Int) * 2309531440337978907883407950143100846476787671338988583378405361913977227759763158062758235586529163404387976871839430798844115135270748160000000000000000000000 + (71434451925727714012028053921863168409016542741220732738677451923006449248689889414342356262474420446424113423757541785767099811027794238081681564317 : Int) * 127190031211576321010209428380715498848755287419515321851175937118024790358547517428991895599724053668855177865309966455595493316650390625) * (76214537531153303960152462354722327933733993154186623251487376943161248516072184216071021774355462392344803236770701216361855799463934689280000000000000000000000 : Int) = (-22589772163141423610263715805852802485370011110262473367978252408848620904493324930570031906823193572241767972303637915944718009526873648598514451649340874688963 : Int) * 127190031211576321010209428380715498848755287419515321851175937118024790358547517428991895599724053668855177865309966455595493316650390625 * 2309531440337978907883407950143100846476787671338988583378405361913977227759763158062758235586529163404387976871839430798844115135270748160000000000000000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082E0LogY) * q11EdgeS005G039082E0LogP6) / ((1 : Rat) - (q11EdgeS005G039082E0LogY ^ 2))))) = N3.frac (-22589772163141423610263715805852802485370011110262473367978252408848620904493324930570031906823193572241767972303637915944718009526873648598514451649340874688963) (76214537531153303960152462354722327933733993154186623251487376943161248516072184216071021774355462392344803236770701216361855799463934689280000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (76214537531153303960152462354722327933733993154186623251487376943161248516072184216071021774355462392344803236770701216361855799463934689280000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (817478194899 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (76214537531153303960152462354722327933733993154186623251487376943161248516072184216071021774355462392344803236770701216361855799463934689280000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-22589772163141423610263715805852802485370011110262473367978252408848620904493324930570031906823193572241767972303637915944718009526873648598514451649340874688963 : Int) * 817478194899 + (1 : Int) * 76214537531153303960152462354722327933733993154186623251487376943161248516072184216071021774355462392344803236770701216361855799463934689280000000000000000000000) * (76214537531153303960152462354722327933733993154186623251487376943161248516072184216071021774355462392344803236770701216361855799463934689280000000000000000000000 : Int) = (-22589772163048192331427502121740273900494315783604642181243507058103581573666390493585333419114263832491391674979728488285322698793281809878514451649340874688963 : Int) * 76214537531153303960152462354722327933733993154186623251487376943161248516072184216071021774355462392344803236770701216361855799463934689280000000000000000000000 * 817478194899 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082E0LogY) * q11EdgeS005G039082E0LogP6) / ((1 : Rat) - (q11EdgeS005G039082E0LogY ^ 2))))) + ((q11EdgeS005G039082E0LogUp - q11EdgeS005G039082E0LogDown) / q11EdgeS005G039082E0LogDown)) = N3.frac (-22589772163048192331427502121740273900494315783604642181243507058103581573666390493585333419114263832491391674979728488285322698793281809878514451649340874688963) (76214537531153303960152462354722327933733993154186623251487376943161248516072184216071021774355462392344803236770701216361855799463934689280000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G039082E0LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (76214537531153303960152462354722327933733993154186623251487376943161248516072184216071021774355462392344803236770701216361855799463934689280000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (76214537531153303960152462354722327933733993154186623251487376943161248516072184216071021774355462392344803236770701216361855799463934689280000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-22589772163048192331427502121740273900494315783604642181243507058103581573666390493585333419114263832491391674979728488285322698793281809878514451649340874688963 : Int) * 200000000000000000000 + (-693147180559945309417 : Int) * 76214537531153303960152462354722327933733993154186623251487376943161248516072184216071021774355462392344803236770701216361855799463934689280000000000000000000000) * (76214537531153303960152462354722327933733993154186623251487376943161248516072184216071021774355462392344803236770701216361855799463934689280000000000000000000000 : Int) = (-286729231200043430269516040692047090210556228538289573028157980454432309484180170934916386974054248564184730156220237264832040755997629061107399665255187639437763 : Int) * 76214537531153303960152462354722327933733993154186623251487376943161248516072184216071021774355462392344803236770701216361855799463934689280000000000000000000000 * 200000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082E0LogY) * q11EdgeS005G039082E0LogP6) / ((1 : Rat) - (q11EdgeS005G039082E0LogY ^ 2))))) + ((q11EdgeS005G039082E0LogUp - q11EdgeS005G039082E0LogDown) / q11EdgeS005G039082E0LogDown)) + ((q11EdgeS005G039082E0LogK : Rat) * L2.lo)) = N3.frac (-286729231200043430269516040692047090210556228538289573028157980454432309484180170934916386974054248564184730156220237264832040755997629061107399665255187639437763) (76214537531153303960152462354722327933733993154186623251487376943161248516072184216071021774355462392344803236770701216361855799463934689280000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (15242907506230660792030492470944465586746798630837324650297475388632249703214436843214204354871092478468960647354140243272371159892786937856000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-4136509043359 : Int) * 15242907506230660792030492470944465586746798630837324650297475388632249703214436843214204354871092478468960647354140243272371159892786937856000000000000000000000 ≤ (-57345846240970267075166271237721847374815131058343221535096392826340198751636593581406084881138026947667754662375983098084231568155140598687408672793179659225817 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-57345846240970267075166271237721847374815131058343221535096392826340198751636593581406084881138026947667754662375983098084231568155140598687408672793179659225817 : Int) * 1099511627776 < ((-4136509043359 : Int)+1) * 15242907506230660792030492470944465586746798630837324650297475388632249703214436843214204354871092478468960647354140243272371159892786937856000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082E0LogY) * q11EdgeS005G039082E0LogP6) / ((1 : Rat) - (q11EdgeS005G039082E0LogY ^ 2))))) + ((q11EdgeS005G039082E0LogK : Rat) * L2.hi))) = N3.frac (-4136509043359) 1099511627776 := root129_rdn_cert (-4136509043359 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (76214537531153303960152462354722327933733993154186623251487376943161248516072184216071021774355462392344803236770701216361855799463934689280000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-4136509043289 : Int)-1) * 76214537531153303960152462354722327933733993154186623251487376943161248516072184216071021774355462392344803236770701216361855799463934689280000000000000000000000 < (-286729231200043430269516040692047090210556228538289573028157980454432309484180170934916386974054248564184730156220237264832040755997629061107399665255187639437763 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-286729231200043430269516040692047090210556228538289573028157980454432309484180170934916386974054248564184730156220237264832040755997629061107399665255187639437763 : Int) * 1099511627776 ≤ (-4136509043289 : Int) * 76214537531153303960152462354722327933733993154186623251487376943161248516072184216071021774355462392344803236770701216361855799463934689280000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082E0LogY) * q11EdgeS005G039082E0LogP6) / ((1 : Rat) - (q11EdgeS005G039082E0LogY ^ 2))))) + ((q11EdgeS005G039082E0LogUp - q11EdgeS005G039082E0LogDown) / q11EdgeS005G039082E0LogDown)) + ((q11EdgeS005G039082E0LogK : Rat) * L2.lo))) = N3.frac (-4136509043289) 1099511627776 := root129_rup_cert (-4136509043289 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G039082E0LogPositive.lo = N3.frac (-4136509043359) (1099511627776) := by simp only [q11EdgeS005G039082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G039082E0LogPositive.hi = N3.frac (-4136509043289) (1099511627776) := by simp only [q11EdgeS005G039082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-4136509043359 : Int) * 1099511627776 = (-4136509043359 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G039082E0LogY) * q11EdgeS005G039082E0LogP6) / ((1 : Rat) - (q11EdgeS005G039082E0LogY ^ 2))))) + ((q11EdgeS005G039082E0LogK : Rat) * L2.hi))) = q11EdgeS005G039082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-4136509043289 : Int) * 1099511627776 = (-4136509043289 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G039082E0LogY * q11EdgeS005G039082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G039082E0LogY) * q11EdgeS005G039082E0LogP6) / ((1 : Rat) - (q11EdgeS005G039082E0LogY ^ 2))))) + ((q11EdgeS005G039082E0LogUp - q11EdgeS005G039082E0LogDown) / q11EdgeS005G039082E0LogDown)) + ((q11EdgeS005G039082E0LogK : Rat) * L2.lo))) = q11EdgeS005G039082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G039082E0LogValue : QI := ⟨((-4136509043359 : Rat) / 1099511627776), ((-4136509043289 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G039082E0LogValue_exact : logI q11EdgeS005G039082E0LogArgument = q11EdgeS005G039082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G039082E0LogArgument q11EdgeS005G039082E0LogK q11EdgeS005G039082E0LogPositive q11EdgeS005G039082E0LogValue q11EdgeS005G039082E0LogK_exact q11EdgeS005G039082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082E0LogArgument = N3.frac (25613584160436406422324642629367942780405341080801) (1102412127017073268393229134119529166632920025000000) := by simp only [q11EdgeS005G039082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1102412127017073268393229134119529166632920025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1102412127017073268393229134119529166632920025000000 < (25613584160436406422324642629367942780405341080801 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G039082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G039082E0LogPositive.lo = N3.frac (-4136509043359) (1099511627776) := by simp only [q11EdgeS005G039082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G039082E0LogPositive.hi = N3.frac (-4136509043289) (1099511627776) := by simp only [q11EdgeS005G039082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G039082E0LogValue.lo = N3.frac (-4136509043359) (1099511627776) := by simp only [q11EdgeS005G039082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G039082E0LogValue.hi = N3.frac (-4136509043289) (1099511627776) := by simp only [q11EdgeS005G039082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-4136509043359 : Int) * 1099511627776 = (-4136509043359 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G039082E0LogPositive.lo = q11EdgeS005G039082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-4136509043289 : Int) * 1099511627776 = (-4136509043289 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G039082E0LogPositive.hi = q11EdgeS005G039082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G039082E0AtanMagnitude : Rat := ((4974246344408377713539599 : Rat) / 932983100370150000000000)
def q11EdgeS005G039082E0AtanReduced : Rat := ((932983100370150000000000 : Rat) / 4974246344408377713539599)
def q11EdgeS005G039082E0AtanRatio : Rat := ((-1242313942927777713539599 : Rat) / 20829968478003660854158396)
def q11EdgeS005G039082E0AtanDown : Rat := ((-8196955669 : Rat) / 137438953472)
def q11EdgeS005G039082E0AtanUp : Rat := ((-65575645351 : Rat) / 1099511627776)
def q11EdgeS005G039082E0AtanIndex : Nat := 1
theorem q11EdgeS005G039082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G039082E0AtanArgument = q11EdgeS005G039082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G039082E0AtanArgument = N3.frac (-4974246344408377713539599) (932983100370150000000000) := by simp only [q11EdgeS005G039082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (932983100370150000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-4974246344408377713539599 : Int) * 1 < (0 : Int) * 932983100370150000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G039082E0AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G039082E0AtanArgument) = N3.frac (4974246344408377713539599) (932983100370150000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-4974246344408377713539599) (932983100370150000000000))
  have hBridge8 : q11EdgeS005G039082E0AtanMagnitude = N3.frac (4974246344408377713539599) (932983100370150000000000) := by simp only [q11EdgeS005G039082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4974246344408377713539599 : Int) * 932983100370150000000000 = (4974246344408377713539599 : Int) * 932983100370150000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G039082E0AtanArgument) = q11EdgeS005G039082E0AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G039082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G039082E0AtanMagnitude = q11EdgeS005G039082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G039082E0AtanMagnitude = N3.frac (4974246344408377713539599) (932983100370150000000000) := by simp only [q11EdgeS005G039082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (932983100370150000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 932983100370150000000000 < (4974246344408377713539599 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G039082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (932983100370150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4974246344408377713539599 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4974246344408377713539599 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 932983100370150000000000 * (4974246344408377713539599 : Int) = (932983100370150000000000 : Int) * 1 * (4974246344408377713539599 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G039082E0AtanMagnitude) = N3.frac (932983100370150000000000) (4974246344408377713539599) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G039082E0AtanReduced = N3.frac (932983100370150000000000) (4974246344408377713539599) := by simp only [q11EdgeS005G039082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (4974246344408377713539599 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4974246344408377713539599 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (932983100370150000000000 : Int) * 4974246344408377713539599 = (932983100370150000000000 : Int) * 4974246344408377713539599 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G039082E0AtanMagnitude) = q11EdgeS005G039082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G039082E0AtanIndex_exact : atIdx q11EdgeS005G039082E0AtanReduced = q11EdgeS005G039082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G039082E0AtanReduced = N3.frac (932983100370150000000000) (4974246344408377713539599) := by simp only [q11EdgeS005G039082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (4974246344408377713539599 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 4974246344408377713539599 ≤ (932983100370150000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G039082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (4974246344408377713539599 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (932983100370150000000000 : Int) * 8 < (3 : Int) * 4974246344408377713539599 := by decide +kernel
  have hBridge25 : q11EdgeS005G039082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G039082E0AtanIndex]
theorem q11EdgeS005G039082E0AtanRatio_exact : (q11EdgeS005G039082E0AtanReduced - (q11EdgeS005G039082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G039082E0AtanReduced * ((q11EdgeS005G039082E0AtanIndex : Rat) / 4)) = q11EdgeS005G039082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G039082E0AtanReduced = N3.frac (932983100370150000000000) (4974246344408377713539599) := by simp only [q11EdgeS005G039082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G039082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G039082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G039082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G039082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4974246344408377713539599 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19896985377633510854158396 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((932983100370150000000000 : Int) * 4 - (1 : Int) * 4974246344408377713539599) * (19896985377633510854158396 : Int) = (-1242313942927777713539599 : Int) * 4974246344408377713539599 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G039082E0AtanReduced - ((q11EdgeS005G039082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1242313942927777713539599) (19896985377633510854158396) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4974246344408377713539599 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4974246344408377713539599 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (932983100370150000000000 : Int) * (1 : Int) * (4974246344408377713539599 : Int) = (233245775092537500000000 : Int) * 4974246344408377713539599 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G039082E0AtanReduced * ((q11EdgeS005G039082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (233245775092537500000000) (4974246344408377713539599) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4974246344408377713539599 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4974246344408377713539599 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 4974246344408377713539599 + (233245775092537500000000 : Int) * 1) * (4974246344408377713539599 : Int) = (5207492119500915213539599 : Int) * 1 * 4974246344408377713539599 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G039082E0AtanReduced * ((q11EdgeS005G039082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5207492119500915213539599) (4974246344408377713539599) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19896985377633510854158396 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4974246344408377713539599 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (20829968478003660854158396 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5207492119500915213539599 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-1242313942927777713539599 : Int) * 4974246344408377713539599 * (20829968478003660854158396 : Int) = (-1242313942927777713539599 : Int) * 19896985377633510854158396 * (5207492119500915213539599 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G039082E0AtanReduced - ((q11EdgeS005G039082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G039082E0AtanReduced * ((q11EdgeS005G039082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1242313942927777713539599) (20829968478003660854158396) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G039082E0AtanRatio = N3.frac (-1242313942927777713539599) (20829968478003660854158396) := by simp only [q11EdgeS005G039082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (20829968478003660854158396 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (20829968478003660854158396 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-1242313942927777713539599 : Int) * 20829968478003660854158396 = (-1242313942927777713539599 : Int) * 20829968478003660854158396 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G039082E0AtanReduced - ((q11EdgeS005G039082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G039082E0AtanReduced * ((q11EdgeS005G039082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G039082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G039082E0AtanDown_exact : rdn q11EdgeS005G039082E0AtanRatio = q11EdgeS005G039082E0AtanDown := by
  have hBridge1 : q11EdgeS005G039082E0AtanRatio = N3.frac (-1242313942927777713539599) (20829968478003660854158396) := by simp only [q11EdgeS005G039082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (20829968478003660854158396 : Nat) := by decide +kernel
  have hInt3 : (-65575645352 : Int) * 20829968478003660854158396 ≤ (-1242313942927777713539599 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1242313942927777713539599 : Int) * 1099511627776 < ((-65575645352 : Int)+1) * 20829968478003660854158396 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G039082E0AtanRatio) = N3.frac (-65575645352) 1099511627776 := root129_rdn_cert (-65575645352 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G039082E0AtanDown = N3.frac (-8196955669) (137438953472) := by simp only [q11EdgeS005G039082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-65575645352 : Int) * 137438953472 = (-8196955669 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G039082E0AtanRatio) = q11EdgeS005G039082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G039082E0AtanUp_exact : rup q11EdgeS005G039082E0AtanRatio = q11EdgeS005G039082E0AtanUp := by
  have hBridge1 : q11EdgeS005G039082E0AtanRatio = N3.frac (-1242313942927777713539599) (20829968478003660854158396) := by simp only [q11EdgeS005G039082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (20829968478003660854158396 : Nat) := by decide +kernel
  have hInt3 : ((-65575645351 : Int)-1) * 20829968478003660854158396 < (-1242313942927777713539599 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1242313942927777713539599 : Int) * 1099511627776 ≤ (-65575645351 : Int) * 20829968478003660854158396 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G039082E0AtanRatio) = N3.frac (-65575645351) 1099511627776 := root129_rup_cert (-65575645351 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G039082E0AtanUp = N3.frac (-65575645351) (1099511627776) := by simp only [q11EdgeS005G039082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-65575645351 : Int) * 1099511627776 = (-65575645351 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G039082E0AtanRatio) = q11EdgeS005G039082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G039082E0AtanH0 : Rat := ((1189020811478195826825535143866941896219269094583721310819610333428957008960119913148372082019922960962195968265371 : Rat) / (495 * 2 ^ 370))
def q11EdgeS005G039082E0AtanH1 : Rat := ((20962213934836921868560258481419649411809800531960681314863953857367116162931938683624089869 : Rat) / (495 * 2 ^ 296))
def q11EdgeS005G039082E0AtanH2 : Rat := ((665568036559744773702701045182218268042279139628617885184226955878411 : Rat) / (495 * 2 ^ 222))
def q11EdgeS005G039082E0AtanH3 : Rat := ((35226937581179454556625950673165133895973067919 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G039082E0AtanH4 : Rat := ((207179414506108428264575 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G039082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G039082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G039082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G039082E0AtanP1 : Rat := ((67190082239551237561 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G039082E0AtanP2 : Rat := ((4514507151357658647234935421006657228721 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G039082E0AtanP3 : Rat := ((303330106770763270921436254482663732559716040681842183189481 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G039082E0AtanP4 : Rat := ((20380774819659441842246124378257423334008021624619820079638567171776243707295841 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G039082E0AtanP5 : Rat := ((1369385936238692939956234047025880117688209801912679168455089544840730243929018405711619356298283801 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G039082E0AtanP6 : Rat := ((92009153673562645933087973290450072371653520611151654554982239495752434945139881431430739030634512727077766389949049361 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G039082E0AtanH6_exact : hsum (-q11EdgeS005G039082E0AtanDown ^ 2) 6 0 = q11EdgeS005G039082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G039082E0AtanDown = N3.frac (-8196955669) (137438953472) := by simp only [q11EdgeS005G039082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8196955669 : Int) * (-8196955669 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67190082239551237561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G039082E0AtanDown * q11EdgeS005G039082E0AtanDown) = N3.frac (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082E0AtanDown ^ 2) = (q11EdgeS005G039082E0AtanDown * q11EdgeS005G039082E0AtanDown) := pow_two q11EdgeS005G039082E0AtanDown
  have hBridge8 : (q11EdgeS005G039082E0AtanDown ^ 2) = N3.frac (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082E0AtanDown ^ 2)) = N3.frac (-67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G039082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G039082E0AtanH5_exact : hsum (-q11EdgeS005G039082E0AtanDown ^ 2) 5 1 = q11EdgeS005G039082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G039082E0AtanDown = N3.frac (-8196955669) (137438953472) := by simp only [q11EdgeS005G039082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8196955669 : Int) * (-8196955669 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67190082239551237561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G039082E0AtanDown * q11EdgeS005G039082E0AtanDown) = N3.frac (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082E0AtanDown ^ 2) = (q11EdgeS005G039082E0AtanDown * q11EdgeS005G039082E0AtanDown) := pow_two q11EdgeS005G039082E0AtanDown
  have hBridge8 : (q11EdgeS005G039082E0AtanDown ^ 2) = N3.frac (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082E0AtanDown ^ 2)) = N3.frac (-67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-67190082239551237561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G039082E0AtanDown ^ 2)) * q11EdgeS005G039082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G039082E0AtanDown ^ 2)) * q11EdgeS005G039082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G039082E0AtanDown ^ 2)) * q11EdgeS005G039082E0AtanH6)) = q11EdgeS005G039082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082E0AtanDown ^ 2) 5 0 q11EdgeS005G039082E0AtanH6 q11EdgeS005G039082E0AtanH5 q11EdgeS005G039082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0e7cd4e6a6068b04 : q11EdgeS005G039082E0AtanH4 = N3.frac (207179414506108428264575) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G039082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082E0AtanH4_exact : hsum (-q11EdgeS005G039082E0AtanDown ^ 2) 4 2 = q11EdgeS005G039082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G039082E0AtanDown = N3.frac (-8196955669) (137438953472) := by simp only [q11EdgeS005G039082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8196955669 : Int) * (-8196955669 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67190082239551237561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G039082E0AtanDown * q11EdgeS005G039082E0AtanDown) = N3.frac (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082E0AtanDown ^ 2) = (q11EdgeS005G039082E0AtanDown * q11EdgeS005G039082E0AtanDown) := pow_two q11EdgeS005G039082E0AtanDown
  have hBridge8 : (q11EdgeS005G039082E0AtanDown ^ 2) = N3.frac (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082E0AtanDown ^ 2)) = N3.frac (-67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082E0AtanH4 = N3.frac (207179414506108428264575) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0e7cd4e6a6068b04
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-67190082239551237561 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-67190082239551237561 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G039082E0AtanDown ^ 2)) * q11EdgeS005G039082E0AtanH5) = N3.frac (-67190082239551237561) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-67190082239551237561 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207179414506108428264575 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G039082E0AtanDown ^ 2)) * q11EdgeS005G039082E0AtanH5)) = N3.frac (207179414506108428264575) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207179414506108428264575 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207179414506108428264575 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G039082E0AtanDown ^ 2)) * q11EdgeS005G039082E0AtanH5)) = q11EdgeS005G039082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082E0AtanDown ^ 2) 4 1 q11EdgeS005G039082E0AtanH5 q11EdgeS005G039082E0AtanH4 q11EdgeS005G039082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e646f9cbb135509c : q11EdgeS005G039082E0AtanH3 = N3.frac (35226937581179454556625950673165133895973067919) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G039082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082E0AtanH3_exact : hsum (-q11EdgeS005G039082E0AtanDown ^ 2) 3 3 = q11EdgeS005G039082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G039082E0AtanDown = N3.frac (-8196955669) (137438953472) := by simp only [q11EdgeS005G039082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8196955669 : Int) * (-8196955669 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67190082239551237561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G039082E0AtanDown * q11EdgeS005G039082E0AtanDown) = N3.frac (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082E0AtanDown ^ 2) = (q11EdgeS005G039082E0AtanDown * q11EdgeS005G039082E0AtanDown) := pow_two q11EdgeS005G039082E0AtanDown
  have hBridge8 : (q11EdgeS005G039082E0AtanDown ^ 2) = N3.frac (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082E0AtanDown ^ 2)) = N3.frac (-67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082E0AtanH3 = N3.frac (35226937581179454556625950673165133895973067919) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e646f9cbb135509c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082E0AtanH4 = N3.frac (207179414506108428264575) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0e7cd4e6a6068b04
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-67190082239551237561 : Int) * (207179414506108428264575 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-13920401899007499938089581529981532785701575 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082E0AtanDown ^ 2)) * q11EdgeS005G039082E0AtanH4) = N3.frac (-13920401899007499938089581529981532785701575) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-13920401899007499938089581529981532785701575 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35226937581179454556625950673165133895973067919 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G039082E0AtanDown ^ 2)) * q11EdgeS005G039082E0AtanH4)) = N3.frac (35226937581179454556625950673165133895973067919) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35226937581179454556625950673165133895973067919 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35226937581179454556625950673165133895973067919 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G039082E0AtanDown ^ 2)) * q11EdgeS005G039082E0AtanH4)) = q11EdgeS005G039082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082E0AtanDown ^ 2) 3 2 q11EdgeS005G039082E0AtanH4 q11EdgeS005G039082E0AtanH3 q11EdgeS005G039082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_299716aa9aa0f398 : q11EdgeS005G039082E0AtanH2 = N3.frac (665568036559744773702701045182218268042279139628617885184226955878411) (((495 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G039082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082E0AtanH2_exact : hsum (-q11EdgeS005G039082E0AtanDown ^ 2) 2 4 = q11EdgeS005G039082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G039082E0AtanDown = N3.frac (-8196955669) (137438953472) := by simp only [q11EdgeS005G039082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8196955669 : Int) * (-8196955669 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67190082239551237561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G039082E0AtanDown * q11EdgeS005G039082E0AtanDown) = N3.frac (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082E0AtanDown ^ 2) = (q11EdgeS005G039082E0AtanDown * q11EdgeS005G039082E0AtanDown) := pow_two q11EdgeS005G039082E0AtanDown
  have hBridge8 : (q11EdgeS005G039082E0AtanDown ^ 2) = N3.frac (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082E0AtanDown ^ 2)) = N3.frac (-67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082E0AtanH2 = N3.frac (665568036559744773702701045182218268042279139628617885184226955878411) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_299716aa9aa0f398
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082E0AtanH3 = N3.frac (35226937581179454556625950673165133895973067919) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e646f9cbb135509c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-67190082239551237561 : Int) * (35226937581179454556625950673165133895973067919 : Int) * (((99 * 2 ^ 222 : Nat) : Int) : Int) = (-338128690446712243061515644303518226048036965852256744617479557937 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082E0AtanDown ^ 2)) * q11EdgeS005G039082E0AtanH3) = N3.frac (-338128690446712243061515644303518226048036965852256744617479557937) (((99 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 222 : Nat) : Int) + (-338128690446712243061515644303518226048036965852256744617479557937 : Int) * 5) * (((495 * 2 ^ 222 : Nat) : Int) : Int) = (665568036559744773702701045182218268042279139628617885184226955878411 : Int) * 5 * ((99 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G039082E0AtanDown ^ 2)) * q11EdgeS005G039082E0AtanH3)) = N3.frac (665568036559744773702701045182218268042279139628617885184226955878411) (((495 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (665568036559744773702701045182218268042279139628617885184226955878411 : Int) * ((495 * 2 ^ 222 : Nat) : Int) = (665568036559744773702701045182218268042279139628617885184226955878411 : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G039082E0AtanDown ^ 2)) * q11EdgeS005G039082E0AtanH3)) = q11EdgeS005G039082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082E0AtanDown ^ 2) 2 3 q11EdgeS005G039082E0AtanH3 q11EdgeS005G039082E0AtanH2 q11EdgeS005G039082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bf3131d291bdb4fa : q11EdgeS005G039082E0AtanH1 = N3.frac (20962213934836921868560258481419649411809800531960681314863953857367116162931938683624089869) (((495 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G039082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082E0AtanH1_exact : hsum (-q11EdgeS005G039082E0AtanDown ^ 2) 1 5 = q11EdgeS005G039082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G039082E0AtanDown = N3.frac (-8196955669) (137438953472) := by simp only [q11EdgeS005G039082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8196955669 : Int) * (-8196955669 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67190082239551237561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G039082E0AtanDown * q11EdgeS005G039082E0AtanDown) = N3.frac (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082E0AtanDown ^ 2) = (q11EdgeS005G039082E0AtanDown * q11EdgeS005G039082E0AtanDown) := pow_two q11EdgeS005G039082E0AtanDown
  have hBridge8 : (q11EdgeS005G039082E0AtanDown ^ 2) = N3.frac (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082E0AtanDown ^ 2)) = N3.frac (-67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082E0AtanH1 = N3.frac (20962213934836921868560258481419649411809800531960681314863953857367116162931938683624089869) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_bf3131d291bdb4fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082E0AtanH2 = N3.frac (665568036559744773702701045182218268042279139628617885184226955878411) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_299716aa9aa0f398
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-67190082239551237561 : Int) * (665568036559744773702701045182218268042279139628617885184226955878411 : Int) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (-44719571112465896083087680302062874033467277719286269821244526599940990877471098892195571 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082E0AtanDown ^ 2)) * q11EdgeS005G039082E0AtanH2) = N3.frac (-44719571112465896083087680302062874033467277719286269821244526599940990877471098892195571) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 296 : Nat) : Int) + (-44719571112465896083087680302062874033467277719286269821244526599940990877471098892195571 : Int) * 3) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (20962213934836921868560258481419649411809800531960681314863953857367116162931938683624089869 : Int) * 3 * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G039082E0AtanDown ^ 2)) * q11EdgeS005G039082E0AtanH2)) = N3.frac (20962213934836921868560258481419649411809800531960681314863953857367116162931938683624089869) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (20962213934836921868560258481419649411809800531960681314863953857367116162931938683624089869 : Int) * ((495 * 2 ^ 296 : Nat) : Int) = (20962213934836921868560258481419649411809800531960681314863953857367116162931938683624089869 : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G039082E0AtanDown ^ 2)) * q11EdgeS005G039082E0AtanH2)) = q11EdgeS005G039082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082E0AtanDown ^ 2) 1 4 q11EdgeS005G039082E0AtanH2 q11EdgeS005G039082E0AtanH1 q11EdgeS005G039082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7fa1f9ef98569173 : q11EdgeS005G039082E0AtanH0 = N3.frac (1189020811478195826825535143866941896219269094583721310819610333428957008960119913148372082019922960962195968265371) (((495 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G039082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082E0AtanH0_exact : hsum (-q11EdgeS005G039082E0AtanDown ^ 2) 0 6 = q11EdgeS005G039082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G039082E0AtanDown = N3.frac (-8196955669) (137438953472) := by simp only [q11EdgeS005G039082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8196955669 : Int) * (-8196955669 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67190082239551237561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G039082E0AtanDown * q11EdgeS005G039082E0AtanDown) = N3.frac (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082E0AtanDown ^ 2) = (q11EdgeS005G039082E0AtanDown * q11EdgeS005G039082E0AtanDown) := pow_two q11EdgeS005G039082E0AtanDown
  have hBridge8 : (q11EdgeS005G039082E0AtanDown ^ 2) = N3.frac (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082E0AtanDown ^ 2)) = N3.frac (-67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082E0AtanH0 = N3.frac (1189020811478195826825535143866941896219269094583721310819610333428957008960119913148372082019922960962195968265371) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_7fa1f9ef98569173
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G039082E0AtanH1 = N3.frac (20962213934836921868560258481419649411809800531960681314863953857367116162931938683624089869) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_bf3131d291bdb4fa
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-67190082239551237561 : Int) * (20962213934836921868560258481419649411809800531960681314863953857367116162931938683624089869 : Int) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (-1408452878204759727084781033637256216916875806927865244501314221289101689972814674507666281348599230631232369509 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G039082E0AtanDown ^ 2)) * q11EdgeS005G039082E0AtanH1) = N3.frac (-1408452878204759727084781033637256216916875806927865244501314221289101689972814674507666281348599230631232369509) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 370 : Nat) : Int) + (-1408452878204759727084781033637256216916875806927865244501314221289101689972814674507666281348599230631232369509 : Int) * 1) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (1189020811478195826825535143866941896219269094583721310819610333428957008960119913148372082019922960962195968265371 : Int) * 1 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G039082E0AtanDown ^ 2)) * q11EdgeS005G039082E0AtanH1)) = N3.frac (1189020811478195826825535143866941896219269094583721310819610333428957008960119913148372082019922960962195968265371) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1189020811478195826825535143866941896219269094583721310819610333428957008960119913148372082019922960962195968265371 : Int) * ((495 * 2 ^ 370 : Nat) : Int) = (1189020811478195826825535143866941896219269094583721310819610333428957008960119913148372082019922960962195968265371 : Int) * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G039082E0AtanDown ^ 2)) * q11EdgeS005G039082E0AtanH1)) = q11EdgeS005G039082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G039082E0AtanDown ^ 2) 0 5 q11EdgeS005G039082E0AtanH1 q11EdgeS005G039082E0AtanH0 q11EdgeS005G039082E0AtanH1_exact hBridge33
theorem q11EdgeS005G039082E0AtanP0_exact : (q11EdgeS005G039082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G039082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G039082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G039082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_01e287ccb9cfbbb5 : q11EdgeS005G039082E0AtanP1 = N3.frac (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G039082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082E0AtanP1_exact : (q11EdgeS005G039082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G039082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G039082E0AtanP1 = N3.frac (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_01e287ccb9cfbbb5
  have hBridge2 : q11EdgeS005G039082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G039082E0AtanDown = N3.frac (-8196955669) (137438953472) := by simp only [q11EdgeS005G039082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8196955669 : Int) * (-8196955669 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67190082239551237561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G039082E0AtanDown * q11EdgeS005G039082E0AtanDown) = N3.frac (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082E0AtanDown ^ 2) = (q11EdgeS005G039082E0AtanDown * q11EdgeS005G039082E0AtanDown) := pow_two q11EdgeS005G039082E0AtanDown
  have hBridge10 : (q11EdgeS005G039082E0AtanDown ^ 2) = N3.frac (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (67190082239551237561 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67190082239551237561 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082E0AtanP0 * (q11EdgeS005G039082E0AtanDown ^ 2)) = N3.frac (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67190082239551237561 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (67190082239551237561 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082E0AtanP0 * (q11EdgeS005G039082E0AtanDown ^ 2)) = q11EdgeS005G039082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082E0AtanDown ^ 2) 0 q11EdgeS005G039082E0AtanP0 q11EdgeS005G039082E0AtanP1 q11EdgeS005G039082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_69134ed9c24c392d : q11EdgeS005G039082E0AtanP2 = N3.frac (4514507151357658647234935421006657228721) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G039082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082E0AtanP2_exact : (q11EdgeS005G039082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G039082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G039082E0AtanP2 = N3.frac (4514507151357658647234935421006657228721) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_69134ed9c24c392d
  have hBridge2 : q11EdgeS005G039082E0AtanP1 = N3.frac (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_01e287ccb9cfbbb5
  have hBridge3 : q11EdgeS005G039082E0AtanDown = N3.frac (-8196955669) (137438953472) := by simp only [q11EdgeS005G039082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8196955669 : Int) * (-8196955669 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67190082239551237561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G039082E0AtanDown * q11EdgeS005G039082E0AtanDown) = N3.frac (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082E0AtanDown ^ 2) = (q11EdgeS005G039082E0AtanDown * q11EdgeS005G039082E0AtanDown) := pow_two q11EdgeS005G039082E0AtanDown
  have hBridge10 : (q11EdgeS005G039082E0AtanDown ^ 2) = N3.frac (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67190082239551237561 : Int) * (67190082239551237561 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (4514507151357658647234935421006657228721 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082E0AtanP1 * (q11EdgeS005G039082E0AtanDown ^ 2)) = N3.frac (4514507151357658647234935421006657228721) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4514507151357658647234935421006657228721 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (4514507151357658647234935421006657228721 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082E0AtanP1 * (q11EdgeS005G039082E0AtanDown ^ 2)) = q11EdgeS005G039082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082E0AtanDown ^ 2) 1 q11EdgeS005G039082E0AtanP1 q11EdgeS005G039082E0AtanP2 q11EdgeS005G039082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_70c1579e0eaa5195 : q11EdgeS005G039082E0AtanP3 = N3.frac (303330106770763270921436254482663732559716040681842183189481) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G039082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082E0AtanP3_exact : (q11EdgeS005G039082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G039082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G039082E0AtanP3 = N3.frac (303330106770763270921436254482663732559716040681842183189481) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_70c1579e0eaa5195
  have hBridge2 : q11EdgeS005G039082E0AtanP2 = N3.frac (4514507151357658647234935421006657228721) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_69134ed9c24c392d
  have hBridge3 : q11EdgeS005G039082E0AtanDown = N3.frac (-8196955669) (137438953472) := by simp only [q11EdgeS005G039082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8196955669 : Int) * (-8196955669 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67190082239551237561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G039082E0AtanDown * q11EdgeS005G039082E0AtanDown) = N3.frac (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082E0AtanDown ^ 2) = (q11EdgeS005G039082E0AtanDown * q11EdgeS005G039082E0AtanDown) := pow_two q11EdgeS005G039082E0AtanDown
  have hBridge10 : (q11EdgeS005G039082E0AtanDown ^ 2) = N3.frac (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4514507151357658647234935421006657228721 : Int) * (67190082239551237561 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (303330106770763270921436254482663732559716040681842183189481 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082E0AtanP2 * (q11EdgeS005G039082E0AtanDown ^ 2)) = N3.frac (303330106770763270921436254482663732559716040681842183189481) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (303330106770763270921436254482663732559716040681842183189481 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (303330106770763270921436254482663732559716040681842183189481 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082E0AtanP2 * (q11EdgeS005G039082E0AtanDown ^ 2)) = q11EdgeS005G039082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082E0AtanDown ^ 2) 2 q11EdgeS005G039082E0AtanP2 q11EdgeS005G039082E0AtanP3 q11EdgeS005G039082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9dd4cc9145ab91cf : q11EdgeS005G039082E0AtanP4 = N3.frac (20380774819659441842246124378257423334008021624619820079638567171776243707295841) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G039082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082E0AtanP4_exact : (q11EdgeS005G039082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G039082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G039082E0AtanP4 = N3.frac (20380774819659441842246124378257423334008021624619820079638567171776243707295841) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_9dd4cc9145ab91cf
  have hBridge2 : q11EdgeS005G039082E0AtanP3 = N3.frac (303330106770763270921436254482663732559716040681842183189481) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_70c1579e0eaa5195
  have hBridge3 : q11EdgeS005G039082E0AtanDown = N3.frac (-8196955669) (137438953472) := by simp only [q11EdgeS005G039082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8196955669 : Int) * (-8196955669 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67190082239551237561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G039082E0AtanDown * q11EdgeS005G039082E0AtanDown) = N3.frac (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082E0AtanDown ^ 2) = (q11EdgeS005G039082E0AtanDown * q11EdgeS005G039082E0AtanDown) := pow_two q11EdgeS005G039082E0AtanDown
  have hBridge10 : (q11EdgeS005G039082E0AtanDown ^ 2) = N3.frac (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (303330106770763270921436254482663732559716040681842183189481 : Int) * (67190082239551237561 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (20380774819659441842246124378257423334008021624619820079638567171776243707295841 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082E0AtanP3 * (q11EdgeS005G039082E0AtanDown ^ 2)) = N3.frac (20380774819659441842246124378257423334008021624619820079638567171776243707295841) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20380774819659441842246124378257423334008021624619820079638567171776243707295841 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (20380774819659441842246124378257423334008021624619820079638567171776243707295841 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082E0AtanP3 * (q11EdgeS005G039082E0AtanDown ^ 2)) = q11EdgeS005G039082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082E0AtanDown ^ 2) 3 q11EdgeS005G039082E0AtanP3 q11EdgeS005G039082E0AtanP4 q11EdgeS005G039082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_22c035e7d0235b62 : q11EdgeS005G039082E0AtanP5 = N3.frac (1369385936238692939956234047025880117688209801912679168455089544840730243929018405711619356298283801) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G039082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082E0AtanP5_exact : (q11EdgeS005G039082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G039082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G039082E0AtanP5 = N3.frac (1369385936238692939956234047025880117688209801912679168455089544840730243929018405711619356298283801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_22c035e7d0235b62
  have hBridge2 : q11EdgeS005G039082E0AtanP4 = N3.frac (20380774819659441842246124378257423334008021624619820079638567171776243707295841) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_9dd4cc9145ab91cf
  have hBridge3 : q11EdgeS005G039082E0AtanDown = N3.frac (-8196955669) (137438953472) := by simp only [q11EdgeS005G039082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8196955669 : Int) * (-8196955669 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67190082239551237561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G039082E0AtanDown * q11EdgeS005G039082E0AtanDown) = N3.frac (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082E0AtanDown ^ 2) = (q11EdgeS005G039082E0AtanDown * q11EdgeS005G039082E0AtanDown) := pow_two q11EdgeS005G039082E0AtanDown
  have hBridge10 : (q11EdgeS005G039082E0AtanDown ^ 2) = N3.frac (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20380774819659441842246124378257423334008021624619820079638567171776243707295841 : Int) * (67190082239551237561 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (1369385936238692939956234047025880117688209801912679168455089544840730243929018405711619356298283801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082E0AtanP4 * (q11EdgeS005G039082E0AtanDown ^ 2)) = N3.frac (1369385936238692939956234047025880117688209801912679168455089544840730243929018405711619356298283801) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1369385936238692939956234047025880117688209801912679168455089544840730243929018405711619356298283801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (1369385936238692939956234047025880117688209801912679168455089544840730243929018405711619356298283801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082E0AtanP4 * (q11EdgeS005G039082E0AtanDown ^ 2)) = q11EdgeS005G039082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082E0AtanDown ^ 2) 4 q11EdgeS005G039082E0AtanP4 q11EdgeS005G039082E0AtanP5 q11EdgeS005G039082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6381775946477143 : q11EdgeS005G039082E0AtanP6 = N3.frac (92009153673562645933087973290450072371653520611151654554982239495752434945139881431430739030634512727077766389949049361) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G039082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082E0AtanP6_exact : (q11EdgeS005G039082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G039082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G039082E0AtanP6 = N3.frac (92009153673562645933087973290450072371653520611151654554982239495752434945139881431430739030634512727077766389949049361) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_6381775946477143
  have hBridge2 : q11EdgeS005G039082E0AtanP5 = N3.frac (1369385936238692939956234047025880117688209801912679168455089544840730243929018405711619356298283801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_22c035e7d0235b62
  have hBridge3 : q11EdgeS005G039082E0AtanDown = N3.frac (-8196955669) (137438953472) := by simp only [q11EdgeS005G039082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8196955669 : Int) * (-8196955669 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67190082239551237561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G039082E0AtanDown * q11EdgeS005G039082E0AtanDown) = N3.frac (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G039082E0AtanDown ^ 2) = (q11EdgeS005G039082E0AtanDown * q11EdgeS005G039082E0AtanDown) := pow_two q11EdgeS005G039082E0AtanDown
  have hBridge10 : (q11EdgeS005G039082E0AtanDown ^ 2) = N3.frac (67190082239551237561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1369385936238692939956234047025880117688209801912679168455089544840730243929018405711619356298283801 : Int) * (67190082239551237561 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (92009153673562645933087973290450072371653520611151654554982239495752434945139881431430739030634512727077766389949049361 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G039082E0AtanP5 * (q11EdgeS005G039082E0AtanDown ^ 2)) = N3.frac (92009153673562645933087973290450072371653520611151654554982239495752434945139881431430739030634512727077766389949049361) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92009153673562645933087973290450072371653520611151654554982239495752434945139881431430739030634512727077766389949049361 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (92009153673562645933087973290450072371653520611151654554982239495752434945139881431430739030634512727077766389949049361 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082E0AtanP5 * (q11EdgeS005G039082E0AtanDown ^ 2)) = q11EdgeS005G039082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082E0AtanDown ^ 2) 5 q11EdgeS005G039082E0AtanP5 q11EdgeS005G039082E0AtanP6 q11EdgeS005G039082E0AtanP5_exact hBridge19
def q11EdgeS005G039082E0AtanSeries : QI := ⟨((-2393343718047899178297119058570829089713382882279941590711127218511388620899996722530517009153185467809003724588619428832103668675653050957016089163 : Rat) / (6435 * 2 ^ 481)), ((-2393343718011357750465659867676737370803658513835845953464453706351185462005199475336116792065341863527395234346680854129769102559928087006272798133 : Rat) / (6435 * 2 ^ 481))⟩
def q11EdgeS005G039082E0AtanShifted : QI := ⟨((710405394924229793651777170875430944176902987035328232512333677793914851009552188484138568228801918670382905445266028394287598575056622739104474254043616271572389 : Rat) / (613689422607421875 * 2 ^ 481)), ((710405394927714655780207823358343518844403166434720526247517625199958811229689970326862155803290021711412374871878201287810672851293154037176537883574034711798363 : Rat) / (613689422607421875 * 2 ^ 481))⟩
def q11EdgeS005G039082E0AtanPositive : QI := ⟨((5308207750699853429811693583194246692901254188253124815929658272476865565192023887351991816293416916203623238511828035372134839664437635804375268713961638388735397 : Rat) / (613689422607421875 * 2 ^ 481)), ((5308207750703338291959282076330849043044199712743115240060247253993979289888726720307070890870568814492182853367301417023452757902166945516536733324914691064291931 : Rat) / (613689422607421875 * 2 ^ 481))⟩
def q11EdgeS005G039082E0AtanValue : QI := ⟨((-1523249997235 : Rat) / 1099511627776), ((-1523249997233 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_783f24a1ddf0182c : q11EdgeS005G039082E0AtanSeries.lo = N3.frac (-2393343718047899178297119058570829089713382882279941590711127218511388620899996722530517009153185467809003724588619428832103668675653050957016089163) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G039082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4c15d73bab066808 : q11EdgeS005G039082E0AtanSeries.hi = N3.frac (-2393343718011357750465659867676737370803658513835845953464453706351185462005199475336116792065341863527395234346680854129769102559928087006272798133) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G039082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082E0AtanSeries_exact : atser q11EdgeS005G039082E0AtanRatio = q11EdgeS005G039082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G039082E0AtanRatio q11EdgeS005G039082E0AtanDown q11EdgeS005G039082E0AtanUp q11EdgeS005G039082E0AtanH0 q11EdgeS005G039082E0AtanP6 q11EdgeS005G039082E0AtanSeries
    q11EdgeS005G039082E0AtanDown_exact q11EdgeS005G039082E0AtanUp_exact q11EdgeS005G039082E0AtanH0_exact q11EdgeS005G039082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082E0AtanDown = N3.frac (-8196955669) (137438953472) := by simp only [q11EdgeS005G039082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G039082E0AtanUp = N3.frac (-65575645351) (1099511627776) := by simp only [q11EdgeS005G039082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G039082E0AtanH0 = N3.frac (1189020811478195826825535143866941896219269094583721310819610333428957008960119913148372082019922960962195968265371) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_7fa1f9ef98569173
  have hBridge7 : q11EdgeS005G039082E0AtanP6 = N3.frac (92009153673562645933087973290450072371653520611151654554982239495752434945139881431430739030634512727077766389949049361) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_6381775946477143
  have hInt8 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-8196955669 : Int) * 1 < (0 : Int) * 137438953472 := by decide +kernel
  have hBridge11 : q11EdgeS005G039082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-8196955669 : Int) * (1189020811478195826825535143866941896219269094583721310819610333428957008960119913148372082019922960962195968265371 : Int) * (((495 * 2 ^ 407 : Nat) : Int) : Int) = (-9746350881205177552589712571478859957908147471884531593838915958971469363352938717001336175834540485802337936761776914838199 : Int) * 137438953472 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G039082E0AtanDown * q11EdgeS005G039082E0AtanH0) = N3.frac (-9746350881205177552589712571478859957908147471884531593838915958971469363352938717001336175834540485802337936761776914838199) (((495 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G039082E0AtanDown) = N3.frac (8196955669) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-8196955669) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (8196955669 : Int) * (92009153673562645933087973290450072371653520611151654554982239495752434945139881431430739030634512727077766389949049361 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (754194953804401506007865257338875304288285600677387899423191340229023623044118055097354031078019133765272747013950524780809777509 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G039082E0AtanDown) * q11EdgeS005G039082E0AtanP6) = N3.frac (754194953804401506007865257338875304288285600677387899423191340229023623044118055097354031078019133765272747013950524780809777509) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (754194953804401506007865257338875304288285600677387899423191340229023623044118055097354031078019133765272747013950524780809777509 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (754194953804401506007865257338875304288285600677387899423191340229023623044118055097354031078019133765272747013950524780809777509 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G039082E0AtanDown) * q11EdgeS005G039082E0AtanP6) / (13 : Rat)) = N3.frac (754194953804401506007865257338875304288285600677387899423191340229023623044118055097354031078019133765272747013950524780809777509) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-9746350881205177552589712571478859957908147471884531593838915958971469363352938717001336175834540485802337936761776914838199 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (754194953804401506007865257338875304288285600677387899423191340229023623044118055097354031078019133765272747013950524780809777509 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (-2393343718047899178297119058570829089713382882279941590711127218511388620899996722530517009153185467809003724588619428832103668675653050957016089163 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G039082E0AtanDown * q11EdgeS005G039082E0AtanH0) - (((-q11EdgeS005G039082E0AtanDown) * q11EdgeS005G039082E0AtanP6) / (13 : Rat))) = N3.frac (-2393343718047899178297119058570829089713382882279941590711127218511388620899996722530517009153185467809003724588619428832103668675653050957016089163) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-9746350881205177552589712571478859957908147471884531593838915958971469363352938717001336175834540485802337936761776914838199 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (754194953804401506007865257338875304288285600677387899423191340229023623044118055097354031078019133765272747013950524780809777509 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (-2393343718047898431644114792213338141926778116793390345308382547897368191940569895797130195476310921428512957349677001212084124864633517955336355253 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G039082E0AtanDown * q11EdgeS005G039082E0AtanH0) + (((-q11EdgeS005G039082E0AtanDown) * q11EdgeS005G039082E0AtanP6) / (13 : Rat))) = N3.frac (-2393343718047898431644114792213338141926778116793390345308382547897368191940569895797130195476310921428512957349677001212084124864633517955336355253) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-65575645351 : Int) * 137438953472 - (-8196955669 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge44 : (q11EdgeS005G039082E0AtanUp - q11EdgeS005G039082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-2393343718047898431644114792213338141926778116793390345308382547897368191940569895797130195476310921428512957349677001212084124864633517955336355253 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 481 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (-2393343718011357750465659867676737370803658513835845953464453706351185462005199475336116792065341863527395234346680854129769102559928087006272798133 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G039082E0AtanDown * q11EdgeS005G039082E0AtanH0) + (((-q11EdgeS005G039082E0AtanDown) * q11EdgeS005G039082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G039082E0AtanUp - q11EdgeS005G039082E0AtanDown)) = N3.frac (-2393343718011357750465659867676737370803658513835845953464453706351185462005199475336116792065341863527395234346680854129769102559928087006272798133) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G039082E0AtanSeries.lo = N3.frac (-2393343718047899178297119058570829089713382882279941590711127218511388620899996722530517009153185467809003724588619428832103668675653050957016089163) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_783f24a1ddf0182c
  have hBridge53 : q11EdgeS005G039082E0AtanSeries.hi = N3.frac (-2393343718011357750465659867676737370803658513835845953464453706351185462005199475336116792065341863527395234346680854129769102559928087006272798133) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4c15d73bab066808
  have hInt54 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-2393343718047899178297119058570829089713382882279941590711127218511388620899996722530517009153185467809003724588619428832103668675653050957016089163 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (-2393343718047899178297119058570829089713382882279941590711127218511388620899996722530517009153185467809003724588619428832103668675653050957016089163 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G039082E0AtanDown * q11EdgeS005G039082E0AtanH0) - (((-q11EdgeS005G039082E0AtanDown) * q11EdgeS005G039082E0AtanP6) / (13 : Rat))) = q11EdgeS005G039082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-2393343718011357750465659867676737370803658513835845953464453706351185462005199475336116792065341863527395234346680854129769102559928087006272798133 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (-2393343718011357750465659867676737370803658513835845953464453706351185462005199475336116792065341863527395234346680854129769102559928087006272798133 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G039082E0AtanDown * q11EdgeS005G039082E0AtanH0) + (((-q11EdgeS005G039082E0AtanDown) * q11EdgeS005G039082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G039082E0AtanUp - q11EdgeS005G039082E0AtanDown)) = q11EdgeS005G039082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3d0920bc21e8a9cb : q11EdgeS005G039082E0AtanShifted.lo = N3.frac (710405394924229793651777170875430944176902987035328232512333677793914851009552188484138568228801918670382905445266028394287598575056622739104474254043616271572389) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G039082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d9470e3faf50487d : q11EdgeS005G039082E0AtanShifted.hi = N3.frac (710405394927714655780207823358343518844403166434720526247517625199958811229689970326862155803290021711412374871878201287810672851293154037176537883574034711798363) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G039082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082E0AtanShifted_exact : atanS q11EdgeS005G039082E0AtanReduced = q11EdgeS005G039082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G039082E0AtanReduced q11EdgeS005G039082E0AtanRatio q11EdgeS005G039082E0AtanIndex q11EdgeS005G039082E0AtanSeries q11EdgeS005G039082E0AtanShifted
    q11EdgeS005G039082E0AtanIndex_exact q11EdgeS005G039082E0AtanRatio_exact q11EdgeS005G039082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G039082E0AtanSeries.lo = N3.frac (-2393343718047899178297119058570829089713382882279941590711127218511388620899996722530517009153185467809003724588619428832103668675653050957016089163) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_783f24a1ddf0182c
  have hBridge9 : q11EdgeS005G039082E0AtanSeries.hi = N3.frac (-2393343718011357750465659867676737370803658513835845953464453706351185462005199475336116792065341863527395234346680854129769102559928087006272798133) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4c15d73bab066808
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (-2393343718047899178297119058570829089713382882279941590711127218511388620899996722530517009153185467809003724588619428832103668675653050957016089163 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) = (710405394924229793651777170875430944176902987035328232512333677793914851009552188484138568228801918670382905445266028394287598575056622739104474254043616271572389 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G039082E0AtanSeries.lo) = N3.frac (710405394924229793651777170875430944176902987035328232512333677793914851009552188484138568228801918670382905445266028394287598575056622739104474254043616271572389) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (-2393343718011357750465659867676737370803658513835845953464453706351185462005199475336116792065341863527395234346680854129769102559928087006272798133 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) = (710405394927714655780207823358343518844403166434720526247517625199958811229689970326862155803290021711412374871878201287810672851293154037176537883574034711798363 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G039082E0AtanSeries.hi) = N3.frac (710405394927714655780207823358343518844403166434720526247517625199958811229689970326862155803290021711412374871878201287810672851293154037176537883574034711798363) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G039082E0AtanShifted.lo = N3.frac (710405394924229793651777170875430944176902987035328232512333677793914851009552188484138568228801918670382905445266028394287598575056622739104474254043616271572389) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3d0920bc21e8a9cb
  have hBridge21 : q11EdgeS005G039082E0AtanShifted.hi = N3.frac (710405394927714655780207823358343518844403166434720526247517625199958811229689970326862155803290021711412374871878201287810672851293154037176537883574034711798363) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d9470e3faf50487d
  have hInt22 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (710405394924229793651777170875430944176902987035328232512333677793914851009552188484138568228801918670382905445266028394287598575056622739104474254043616271572389 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (710405394924229793651777170875430944176902987035328232512333677793914851009552188484138568228801918670382905445266028394287598575056622739104474254043616271572389 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G039082E0AtanSeries.lo) = q11EdgeS005G039082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (710405394927714655780207823358343518844403166434720526247517625199958811229689970326862155803290021711412374871878201287810672851293154037176537883574034711798363 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (710405394927714655780207823358343518844403166434720526247517625199958811229689970326862155803290021711412374871878201287810672851293154037176537883574034711798363 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G039082E0AtanSeries.hi) = q11EdgeS005G039082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G039082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_92e60fa9991a8c89 : q11EdgeS005G039082E0AtanPositive.lo = N3.frac (5308207750699853429811693583194246692901254188253124815929658272476865565192023887351991816293416916203623238511828035372134839664437635804375268713961638388735397) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G039082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e0512ecfa09a0933 : q11EdgeS005G039082E0AtanPositive.hi = N3.frac (5308207750703338291959282076330849043044199712743115240060247253993979289888726720307070890870568814492182853367301417023452757902166945516536733324914691064291931) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G039082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082E0AtanPositive_exact : atanP q11EdgeS005G039082E0AtanMagnitude = q11EdgeS005G039082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G039082E0AtanMagnitude q11EdgeS005G039082E0AtanReduced q11EdgeS005G039082E0AtanShifted q11EdgeS005G039082E0AtanPositive
    q11EdgeS005G039082E0AtanReduced_exact q11EdgeS005G039082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082E0AtanMagnitude = N3.frac (4974246344408377713539599) (932983100370150000000000) := by simp only [q11EdgeS005G039082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (932983100370150000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 932983100370150000000000 < (4974246344408377713539599 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G039082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G039082E0AtanShifted.lo = N3.frac (710405394924229793651777170875430944176902987035328232512333677793914851009552188484138568228801918670382905445266028394287598575056622739104474254043616271572389) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3d0920bc21e8a9cb
  have hBridge24 : q11EdgeS005G039082E0AtanShifted.hi = N3.frac (710405394927714655780207823358343518844403166434720526247517625199958811229689970326862155803290021711412374871878201287810672851293154037176537883574034711798363) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d9470e3faf50487d
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) - (710405394927714655780207823358343518844403166434720526247517625199958811229689970326862155803290021711412374871878201287810672851293154037176537883574034711798363 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) = (5308207750699853429811693583194246692901254188253124815929658272476865565192023887351991816293416916203623238511828035372134839664437635804375268713961638388735397 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G039082E0AtanShifted.hi) = N3.frac (5308207750699853429811693583194246692901254188253124815929658272476865565192023887351991816293416916203623238511828035372134839664437635804375268713961638388735397) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) - (710405394924229793651777170875430944176902987035328232512333677793914851009552188484138568228801918670382905445266028394287598575056622739104474254043616271572389 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) = (5308207750703338291959282076330849043044199712743115240060247253993979289888726720307070890870568814492182853367301417023452757902166945516536733324914691064291931 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G039082E0AtanShifted.lo) = N3.frac (5308207750703338291959282076330849043044199712743115240060247253993979289888726720307070890870568814492182853367301417023452757902166945516536733324914691064291931) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G039082E0AtanPositive.lo = N3.frac (5308207750699853429811693583194246692901254188253124815929658272476865565192023887351991816293416916203623238511828035372134839664437635804375268713961638388735397) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_92e60fa9991a8c89
  have hBridge46 : q11EdgeS005G039082E0AtanPositive.hi = N3.frac (5308207750703338291959282076330849043044199712743115240060247253993979289888726720307070890870568814492182853367301417023452757902166945516536733324914691064291931) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e0512ecfa09a0933
  have hInt47 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (5308207750699853429811693583194246692901254188253124815929658272476865565192023887351991816293416916203623238511828035372134839664437635804375268713961638388735397 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (5308207750699853429811693583194246692901254188253124815929658272476865565192023887351991816293416916203623238511828035372134839664437635804375268713961638388735397 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G039082E0AtanShifted.hi) = q11EdgeS005G039082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (5308207750703338291959282076330849043044199712743115240060247253993979289888726720307070890870568814492182853367301417023452757902166945516536733324914691064291931 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (5308207750703338291959282076330849043044199712743115240060247253993979289888726720307070890870568814492182853367301417023452757902166945516536733324914691064291931 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G039082E0AtanShifted.lo) = q11EdgeS005G039082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G039082E0AtanValue_exact : atanI q11EdgeS005G039082E0AtanArgument = q11EdgeS005G039082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G039082E0AtanArgument q11EdgeS005G039082E0AtanMagnitude q11EdgeS005G039082E0AtanPositive q11EdgeS005G039082E0AtanValue
    q11EdgeS005G039082E0AtanMagnitude_exact q11EdgeS005G039082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082E0AtanArgument = N3.frac (-4974246344408377713539599) (932983100370150000000000) := by simp only [q11EdgeS005G039082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (932983100370150000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-4974246344408377713539599 : Int) * 1 < (0 : Int) * 932983100370150000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G039082E0AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G039082E0AtanPositive.lo = N3.frac (5308207750699853429811693583194246692901254188253124815929658272476865565192023887351991816293416916203623238511828035372134839664437635804375268713961638388735397) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_92e60fa9991a8c89
  have hBridge10 : q11EdgeS005G039082E0AtanPositive.hi = N3.frac (5308207750703338291959282076330849043044199712743115240060247253993979289888726720307070890870568814492182853367301417023452757902166945516536733324914691064291931) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e0512ecfa09a0933
  have hBridge11 : (-q11EdgeS005G039082E0AtanPositive.hi) = N3.frac (-5308207750703338291959282076330849043044199712743115240060247253993979289888726720307070890870568814492182853367301417023452757902166945516536733324914691064291931) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (5308207750703338291959282076330849043044199712743115240060247253993979289888726720307070890870568814492182853367301417023452757902166945516536733324914691064291931) (((613689422607421875 * 2 ^ 481 : Nat) : Int)))
  have hInt12 : 0 < ((613689422607421875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : (-1523249997235 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) ≤ (-5308207750703338291959282076330849043044199712743115240060247253993979289888726720307070890870568814492182853367301417023452757902166945516536733324914691064291931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3297122834636775870571677017717616805005636628167603290671563899754415530126643234671250948628221874908329302941607390118751844149163078025743331564217077327724544 rfl
  have hInt14 : (-5308207750703338291959282076330849043044199712743115240060247253993979289888726720307070890870568814492182853367301417023452757902166945516536733324914691064291931 : Int) * 1099511627776 < ((-1523249997235 : Int)+1) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 534445296101179224517392000402009274075370194046349604641446322716681870406115814834778137144019876650639489356948292699128352135363769040368668435782922672275455 rfl
  have hBridge15 : (rdn (-q11EdgeS005G039082E0AtanPositive.hi)) = N3.frac (-1523249997235) 1099511627776 := root129_rdn_cert (-1523249997235 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G039082E0AtanPositive.lo) = N3.frac (-5308207750699853429811693583194246692901254188253124815929658272476865565192023887351991816293416916203623238511828035372134839664437635804375268713961638388735397) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (5308207750699853429811693583194246692901254188253124815929658272476865565192023887351991816293416916203623238511828035372134839664437635804375268713961638388735397) (((613689422607421875 * 2 ^ 481 : Nat) : Int)))
  have hInt17 : 0 < ((613689422607421875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((-1523249997233 : Int)-1) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) < (-5308207750699853429811693583194246692901254188253124815929658272476865565192023887351991816293416916203623238511828035372134839664437635804375268713961638388735397 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3297201156368812017115261931295130641208073260430171056850243119865381892183493760285204448118550811506529353122906844542302307548134208688840837581653782380412927 rfl
  have hInt19 : (-5308207750699853429811693583194246692901254188253124815929658272476865565192023887351991816293416916203623238511828035372134839664437635804375268713961638388735397 : Int) * 1099511627776 ≤ (-1523249997233 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 534366974369143077973807086824495437872933561783781838462767102605715508349265289220824637653690940052439439175648838275577888736392638377271162418346217619587072 rfl
  have hBridge20 : (rup (-q11EdgeS005G039082E0AtanPositive.lo)) = N3.frac (-1523249997233) 1099511627776 := root129_rup_cert (-1523249997233 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G039082E0AtanValue.lo = N3.frac (-1523249997235) (1099511627776) := by simp only [q11EdgeS005G039082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G039082E0AtanValue.hi = N3.frac (-1523249997233) (1099511627776) := by simp only [q11EdgeS005G039082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1523249997235 : Int) * 1099511627776 = (-1523249997235 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G039082E0AtanPositive.hi)) = q11EdgeS005G039082E0AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1523249997233 : Int) * 1099511627776 = (-1523249997233 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G039082E0AtanPositive.lo)) = q11EdgeS005G039082E0AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G039082E0 : EV := ⟨⟨((431776007393 : Rat) / 1099511627776), ((431776007399 : Rat) / 1099511627776)⟩, ⟨((-4136509043359 : Rat) / 2199023255552), ((-4136509043289 : Rat) / 2199023255552)⟩, ⟨((-1523249997235 : Rat) / 1099511627776), ((-1523249997233 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G039082E0AtU_exact : edge q11EdgeS005G039082E0U q11EdgeS005G039082Y = q11EdgeS005G039082E0 := by
  refine q11Edge082_exact q11EdgeS005G039082E0U q11EdgeS005G039082Y q11EdgeS005G039082E0LogArgument q11EdgeS005G039082E0AtanArgument q11EdgeS005G039082E0LogValue q11EdgeS005G039082E0AtanValue q11EdgeS005G039082E0
    q11EdgeS005G039082E0LogArgument_exact q11EdgeS005G039082E0AtanArgument_exact q11EdgeS005G039082E0LogValue_exact q11EdgeS005G039082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G039082E0U = N3.frac (-4974246344408377713539599) (33202592173158307014245000) := by simp only [q11EdgeS005G039082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-4974246344408377713539599 : Int) * 1 < (0 : Int) * 33202592173158307014245000 := by decide +kernel
  have hBridge19 : q11EdgeS005G039082E0U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (6640518434631661402849 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 6640518434631661402849 ≤ (186596620074030000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G039082E0LogValue.lo = N3.frac (-4136509043359) (1099511627776) := by simp only [q11EdgeS005G039082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G039082E0LogValue.hi = N3.frac (-4136509043289) (1099511627776) := by simp only [q11EdgeS005G039082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-4136509043359 : Int) * (2199023255552 : Int) = (-4136509043359 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082E0LogValue.lo) = N3.frac (-4136509043359) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-4136509043289 : Int) * (2199023255552 : Int) = (-4136509043289 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082E0LogValue.hi) = N3.frac (-4136509043289) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G039082E0AtanValue.lo = N3.frac (-1523249997235) (1099511627776) := by simp only [q11EdgeS005G039082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G039082E0AtanValue.hi = N3.frac (-1523249997233) (1099511627776) := by simp only [q11EdgeS005G039082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-4136509043289 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-6335532298841 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082E0LogValue.hi) - (1 : Rat)) = N3.frac (-6335532298841) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (73013272333383934800337756739338240000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-4974246344408377713539599 : Int) * (-6335532298841 : Int) * (73013272333383934800337756739338240000 : Int) = (31514498377391049881560967023555304759 : Int) * 33202592173158307014245000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082E0LogValue.hi) - (1 : Rat))) = N3.frac (31514498377391049881560967023555304759) (73013272333383934800337756739338240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (186596620074030000000 : Int) * (-1523249997235 : Int) * (57041619010456199062763872452608 : Int) = (-2220572664154894867150836328125 : Int) * 6640518434631661402849 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G039082Y * q11EdgeS005G039082E0AtanValue.lo) = N3.frac (-2220572664154894867150836328125) (57041619010456199062763872452608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (73013272333383934800337756739338240000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (73013272333383934800337756739338240000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((31514498377391049881560967023555304759 : Int) * 57041619010456199062763872452608 + (-2220572664154894867150836328125 : Int) * 73013272333383934800337756739338240000) * (73013272333383934800337756739338240000 : Int) = (28672165367272784451607896523555304759 : Int) * 73013272333383934800337756739338240000 * 57041619010456199062763872452608 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082E0AtanValue.lo)) = N3.frac (28672165367272784451607896523555304759) (73013272333383934800337756739338240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-4136509043359 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-6335532298911 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082E0LogValue.lo) - (1 : Rat)) = N3.frac (-6335532298911) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (73013272333383934800337756739338240000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-4974246344408377713539599 : Int) * (-6335532298911 : Int) * (73013272333383934800337756739338240000 : Int) = (31514498377739247125669553463503076689 : Int) * 33202592173158307014245000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082E0LogValue.lo) - (1 : Rat))) = N3.frac (31514498377739247125669553463503076689) (73013272333383934800337756739338240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (186596620074030000000 : Int) * (-1523249997233 : Int) * (57041619010456199062763872452608 : Int) = (-2220572664151979294962179609375 : Int) * 6640518434631661402849 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G039082Y * q11EdgeS005G039082E0AtanValue.hi) = N3.frac (-2220572664151979294962179609375) (57041619010456199062763872452608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (73013272333383934800337756739338240000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (5616405564106456523102904364564480000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((31514498377739247125669553463503076689 : Int) * 57041619010456199062763872452608 + (-2220572664151979294962179609375 : Int) * 73013272333383934800337756739338240000) * (5616405564106456523102904364564480000 : Int) = (2205551182124977971393689504884852053 : Int) * 73013272333383934800337756739338240000 * 57041619010456199062763872452608 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082E0AtanValue.hi)) = N3.frac (2205551182124977971393689504884852053) (5616405564106456523102904364564480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (73013272333383934800337756739338240000 : Nat) := by decide +kernel
  have hInt79 : (431776007393 : Int) * 73013272333383934800337756739338240000 ≤ (28672165367272784451607896523555304759 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (28672165367272784451607896523555304759 : Int) * 1099511627776 < ((431776007393 : Int)+1) * 73013272333383934800337756739338240000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082E0AtanValue.lo))) = N3.frac (431776007393) 1099511627776 := root129_rdn_cert (431776007393 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5616405564106456523102904364564480000 : Nat) := by decide +kernel
  have hInt83 : ((431776007399 : Int)-1) * 5616405564106456523102904364564480000 < (2205551182124977971393689504884852053 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (2205551182124977971393689504884852053 : Int) * 1099511627776 ≤ (431776007399 : Int) * 5616405564106456523102904364564480000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082E0AtanValue.hi))) = N3.frac (431776007399) 1099511627776 := root129_rup_cert (431776007399 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G039082E0.g.lo = N3.frac (431776007393) (1099511627776) := by simp only [q11EdgeS005G039082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (431776007393 : Int) * 1099511627776 = (431776007393 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082E0AtanValue.lo))) = q11EdgeS005G039082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G039082E0.g.hi = N3.frac (431776007399) (1099511627776) := by simp only [q11EdgeS005G039082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (431776007399 : Int) * 1099511627776 = (431776007399 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G039082Y * q11EdgeS005G039082E0AtanValue.hi))) = q11EdgeS005G039082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G039082E0.l.lo = N3.frac (-4136509043359) (2199023255552) := by simp only [q11EdgeS005G039082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-4136509043359 : Int) * 2199023255552 = (-4136509043359 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082E0LogValue.lo) = q11EdgeS005G039082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G039082E0.l.hi = N3.frac (-4136509043289) (2199023255552) := by simp only [q11EdgeS005G039082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-4136509043289 : Int) * 2199023255552 = (-4136509043289 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G039082E0LogValue.hi) = q11EdgeS005G039082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G039082E0.a.lo = N3.frac (-1523249997235) (1099511627776) := by simp only [q11EdgeS005G039082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1523249997235 : Int) * 1099511627776 = (-1523249997235 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G039082E0AtanValue.lo = q11EdgeS005G039082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G039082E0.a.hi = N3.frac (-1523249997233) (1099511627776) := by simp only [q11EdgeS005G039082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1523249997233 : Int) * 1099511627776 = (-1523249997233 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G039082E0AtanValue.hi = q11EdgeS005G039082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G039082E0_exact : edge (q11EdgeS005G039082X) q11EdgeS005G039082Y = q11EdgeS005G039082E0 := by
  rw [q11EdgeS005G039082E0U_exact]
  exact q11EdgeS005G039082E0AtU_exact

end Li2Lean.P0.Q11Data
end
