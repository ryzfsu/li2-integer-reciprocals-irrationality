/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G008.Coordinates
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

def q11EdgeS005G008082E2U : Rat := ((-2314990337136800649559 : Rat) / 2562896631539764045000)
def q11EdgeS005G008082E2LogArgument : Rat := ((13965381792858853718148156040485764326894481 : Rat) / 6568439143957869066222210014274762025000000)
def q11EdgeS005G008082E2AtanArgument : Rat := ((-2314990337136800649559 : Rat) / 2933632821575000000000)
theorem q11EdgeS005G008082E2U_exact : q11EdgeS005G008082X - 2 = q11EdgeS005G008082E2U := by
  have hBridge1 : q11EdgeS005G008082X = N3.frac (2810802925942727440441) (2562896631539764045000) := by simp only [q11EdgeS005G008082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((2810802925942727440441 : Int) * 1 - (2 : Int) * 2562896631539764045000) * (2562896631539764045000 : Int) = (-2314990337136800649559 : Int) * 2562896631539764045000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G008082X - (2 : Rat)) = N3.frac (-2314990337136800649559) (2562896631539764045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G008082E2U = N3.frac (-2314990337136800649559) (2562896631539764045000) := by simp only [q11EdgeS005G008082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-2314990337136800649559 : Int) * 2562896631539764045000 = (-2314990337136800649559 : Int) * 2562896631539764045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G008082X - (2 : Rat)) = q11EdgeS005G008082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G008082E2LogArgument_exact : q11EdgeS005G008082E2U ^ 2 + q11EdgeS005G008082Y ^ 2 = q11EdgeS005G008082E2LogArgument := by
  have hBridge1 : q11EdgeS005G008082E2U = N3.frac (-2314990337136800649559) (2562896631539764045000) := by simp only [q11EdgeS005G008082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2314990337136800649559 : Int) * (-2314990337136800649559 : Int) * (6568439143957869066222210014274762025000000 : Int) = (5359180261036757932667531040485764326894481 : Int) * 2562896631539764045000 * 2562896631539764045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082E2U * q11EdgeS005G008082E2U) = N3.frac (5359180261036757932667531040485764326894481) (6568439143957869066222210014274762025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082E2U ^ 2) = (q11EdgeS005G008082E2U * q11EdgeS005G008082E2U) := pow_two q11EdgeS005G008082E2U
  have hBridge8 : (q11EdgeS005G008082E2U ^ 2) = N3.frac (5359180261036757932667531040485764326894481) (6568439143957869066222210014274762025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082Y = N3.frac (586726564315000000) (512579326307952809) := by simp only [q11EdgeS005G008082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (262737565758314762648888400570990481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (586726564315000000 : Int) * (586726564315000000 : Int) * (262737565758314762648888400570990481 : Int) = (344248061272883831419225000000000000 : Int) * 512579326307952809 * 512579326307952809 := by decide +kernel
  have hBridge14 : (q11EdgeS005G008082Y * q11EdgeS005G008082Y) = N3.frac (344248061272883831419225000000000000) (262737565758314762648888400570990481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G008082Y ^ 2) = (q11EdgeS005G008082Y * q11EdgeS005G008082Y) := pow_two q11EdgeS005G008082Y
  have hBridge16 : (q11EdgeS005G008082Y ^ 2) = N3.frac (344248061272883831419225000000000000) (262737565758314762648888400570990481) := hBridge15.trans hBridge14
  have hInt17 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (262737565758314762648888400570990481 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((5359180261036757932667531040485764326894481 : Int) * 262737565758314762648888400570990481 + (344248061272883831419225000000000000 : Int) * 6568439143957869066222210014274762025000000) * (6568439143957869066222210014274762025000000 : Int) = (13965381792858853718148156040485764326894481 : Int) * 6568439143957869066222210014274762025000000 * 262737565758314762648888400570990481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G008082E2U ^ 2) + (q11EdgeS005G008082Y ^ 2)) = N3.frac (13965381792858853718148156040485764326894481) (6568439143957869066222210014274762025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G008082E2LogArgument = N3.frac (13965381792858853718148156040485764326894481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13965381792858853718148156040485764326894481 : Int) * 6568439143957869066222210014274762025000000 = (13965381792858853718148156040485764326894481 : Int) * 6568439143957869066222210014274762025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G008082E2U ^ 2) + (q11EdgeS005G008082Y ^ 2)) = q11EdgeS005G008082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G008082E2AtanArgument_exact : q11EdgeS005G008082E2U / q11EdgeS005G008082Y = q11EdgeS005G008082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G008082E2U = N3.frac (-2314990337136800649559) (2562896631539764045000) := by simp only [q11EdgeS005G008082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082Y = N3.frac (586726564315000000) (512579326307952809) := by simp only [q11EdgeS005G008082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (586726564315000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-2314990337136800649559 : Int) * 512579326307952809 * (2933632821575000000000 : Int) = (-2314990337136800649559 : Int) * 2562896631539764045000 * (586726564315000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082E2U / q11EdgeS005G008082Y) = N3.frac (-2314990337136800649559) (2933632821575000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G008082E2AtanArgument = N3.frac (-2314990337136800649559) (2933632821575000000000) := by simp only [q11EdgeS005G008082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-2314990337136800649559 : Int) * 2933632821575000000000 = (-2314990337136800649559 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G008082E2U / q11EdgeS005G008082Y) = q11EdgeS005G008082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G008082E2LogK : Int := 1
def q11EdgeS005G008082E2LogDown : Rat := ((146106815971 : Rat) / 137438953472)
def q11EdgeS005G008082E2LogUp : Rat := ((1168854527769 : Rat) / 1099511627776)
def q11EdgeS005G008082E2LogY : Rat := ((8667862499 : Rat) / 283545769443)
theorem q11EdgeS005G008082E2LogK_exact : logRed q11EdgeS005G008082E2LogArgument = q11EdgeS005G008082E2LogK := by
  have hBridge1 : q11EdgeS005G008082E2LogArgument = N3.frac (13965381792858853718148156040485764326894481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (6568439143957869066222210014274762025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-1908896218176777597522383453884407807456079 : Int) * 13965381792858853718148156040485764326894481 + (4058569152506421275966000878828309175453955 : Int) * 6568439143957869066222210014274762025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G008082E2LogArgument.num = (13965381792858853718148156040485764326894481 : Int) ∧ q11EdgeS005G008082E2LogArgument.den = (6568439143957869066222210014274762025000000 : Nat) := N3.canonical hInt2 (-1908896218176777597522383453884407807456079) (4058569152506421275966000878828309175453955) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13965381792858853718148156040485764326894481 := by decide +kernel
  have hInt6 : (13965381792858853718148156040485764326894481 : Nat) < 2 ^ (143 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 13965381792858853718148156040485764326894481 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6568439143957869066222210014274762025000000 := by decide +kernel
  have hInt9 : (6568439143957869066222210014274762025000000 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 6568439143957869066222210014274762025000000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (13136878287915738132444420028549524050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13965381792858853718148156040485764326894481 : Int) * 1 * (13136878287915738132444420028549524050000000 : Int) = (13965381792858853718148156040485764326894481 : Int) * 6568439143957869066222210014274762025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082E2LogArgument / pow2z (1 : Int)) = N3.frac (13965381792858853718148156040485764326894481) (13136878287915738132444420028549524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (13136878287915738132444420028549524050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (13965381792858853718148156040485764326894481 : Int) * 3 ≤ (4 : Int) * 13136878287915738132444420028549524050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G008082E2LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (13136878287915738132444420028549524050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 13136878287915738132444420028549524050000000 ≤ (13965381792858853718148156040485764326894481 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G008082E2LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G008082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G008082E2LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13965381792858853718148156040485764326894481 : Int) - (Nat.log2 6568439143957869066222210014274762025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G008082E2LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G008082E2LogDown_exact : rdn (q11EdgeS005G008082E2LogArgument / pow2z q11EdgeS005G008082E2LogK) = q11EdgeS005G008082E2LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G008082E2LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G008082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G008082E2LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082E2LogArgument = N3.frac (13965381792858853718148156040485764326894481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (13136878287915738132444420028549524050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13965381792858853718148156040485764326894481 : Int) * 1 * (13136878287915738132444420028549524050000000 : Int) = (13965381792858853718148156040485764326894481 : Int) * 6568439143957869066222210014274762025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082E2LogArgument / pow2z q11EdgeS005G008082E2LogK) = N3.frac (13965381792858853718148156040485764326894481) (13136878287915738132444420028549524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13136878287915738132444420028549524050000000 : Nat) := by decide +kernel
  have hInt17 : (1168854527768 : Int) * 13136878287915738132444420028549524050000000 ≤ (13965381792858853718148156040485764326894481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (13965381792858853718148156040485764326894481 : Int) * 1099511627776 < ((1168854527768 : Int)+1) * 13136878287915738132444420028549524050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G008082E2LogArgument / pow2z q11EdgeS005G008082E2LogK)) = N3.frac (1168854527768) 1099511627776 := root129_rdn_cert (1168854527768 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G008082E2LogDown = N3.frac (146106815971) (137438953472) := by simp only [q11EdgeS005G008082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1168854527768 : Int) * 137438953472 = (146106815971 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G008082E2LogArgument / pow2z q11EdgeS005G008082E2LogK)) = q11EdgeS005G008082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G008082E2LogUp_exact : rup (q11EdgeS005G008082E2LogArgument / pow2z q11EdgeS005G008082E2LogK) = q11EdgeS005G008082E2LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G008082E2LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G008082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G008082E2LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082E2LogArgument = N3.frac (13965381792858853718148156040485764326894481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (13136878287915738132444420028549524050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13965381792858853718148156040485764326894481 : Int) * 1 * (13136878287915738132444420028549524050000000 : Int) = (13965381792858853718148156040485764326894481 : Int) * 6568439143957869066222210014274762025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082E2LogArgument / pow2z q11EdgeS005G008082E2LogK) = N3.frac (13965381792858853718148156040485764326894481) (13136878287915738132444420028549524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13136878287915738132444420028549524050000000 : Nat) := by decide +kernel
  have hInt17 : ((1168854527769 : Int)-1) * 13136878287915738132444420028549524050000000 < (13965381792858853718148156040485764326894481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (13965381792858853718148156040485764326894481 : Int) * 1099511627776 ≤ (1168854527769 : Int) * 13136878287915738132444420028549524050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G008082E2LogArgument / pow2z q11EdgeS005G008082E2LogK)) = N3.frac (1168854527769) 1099511627776 := root129_rup_cert (1168854527769 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G008082E2LogUp = N3.frac (1168854527769) (1099511627776) := by simp only [q11EdgeS005G008082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1168854527769 : Int) * 1099511627776 = (1168854527769 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G008082E2LogArgument / pow2z q11EdgeS005G008082E2LogK)) = q11EdgeS005G008082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G008082E2LogY_exact : logCoordinate q11EdgeS005G008082E2LogDown = q11EdgeS005G008082E2LogY := by
  have hBridge1 : q11EdgeS005G008082E2LogDown = N3.frac (146106815971) (137438953472) := by simp only [q11EdgeS005G008082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((146106815971 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (8667862499 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G008082E2LogDown - (1 : Rat)) = N3.frac (8667862499) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((146106815971 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (283545769443 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G008082E2LogDown + (1 : Rat)) = N3.frac (283545769443) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (283545769443 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (283545769443 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8667862499 : Int) * 137438953472 * (283545769443 : Int) = (8667862499 : Int) * 137438953472 * (283545769443 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G008082E2LogDown - (1 : Rat)) / (q11EdgeS005G008082E2LogDown + (1 : Rat))) = N3.frac (8667862499) (283545769443) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G008082E2LogDown = ((q11EdgeS005G008082E2LogDown - (1 : Rat)) / (q11EdgeS005G008082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G008082E2LogDown = N3.frac (8667862499) (283545769443) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G008082E2LogY = N3.frac (8667862499) (283545769443) := by simp only [q11EdgeS005G008082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (283545769443 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (283545769443 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8667862499 : Int) * 283545769443 = (8667862499 : Int) * 283545769443 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G008082E2LogDown = q11EdgeS005G008082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G008082E2LogH0 : Rat := ((47914175748567467792032550913769760636557551989116062809941707174227959215707460680750558445469396533028759479798404 : Rat) / 47899246817422999953507791391499818297639530822723686615498007559475953509373414180364798592293980547456752576577995)
def q11EdgeS005G008082E2LogH1 : Rat := ((198703120867861535739060299720328954927300462527319019095843930592671600323579467679683495409 : Rat) / 595775089619457553910321198242308405369952067513769526939979775221013207792869957790123760755)
def q11EdgeS005G008082E2LogH2 : Rat := ((1483050695884816947455091420947572338139145939814546172759449004641824 : Rat) / 7410303522391983877351936210813306325209694738939925039234688100587995)
def q11EdgeS005G008082E2LogH3 : Rat := ((2635344488958238954978443064417907798708279845 : Rat) / 18434002780831150911387492230368108876784450151)
def q11EdgeS005G008082E2LogH4 : Rat := ((10926622513851434229108 : Rat) / 98264470784361337536971)
def q11EdgeS005G008082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G008082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G008082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G008082E2LogP1 : Rat := ((75131840301570525001 : Rat) / 80398203369022912530249)
def q11EdgeS005G008082E2LogP2 : Rat := ((5644793427100696957127045229378766050001 : Rat) / 6463871104966767202694315457401804411340002001)
def q11EdgeS005G008082E2LogP3 : Rat := ((424103718300284545004307224500254968745734078620356586575001 : Rat) / 519683623648268999190915006992102002027692877795786950803471633028249)
def q11EdgeS005G008082E2LogP4 : Rat := ((31863692834639231372429431306632577769848554260461924374177068711091360032100001 : Rat) / 41781629661624295988516032084525524532438196942524096694492088132382744442616854182684004001)
def q11EdgeS005G008082E2LogP5 : Rat := ((2393977881470411765809103327635563127756870294391533884761109488362059265853203975687345514102625001 : Rat) / 3359167958624470126609637318364922322172122940814388411995964166508703233124888786674933927251785648782681349526249)
def q11EdgeS005G008082E2LogP6 : Rat := ((179863963876127108078700847818081459284641622294894631348766415779188920705189096961532888336249391675142710943798150001 : Rat) / 270071068688195693776490254349442363588754033543992854119274442777387593848673676782149733290946364190963855328451736182181229322032006001)
theorem q11EdgeS005G008082E2LogH6_exact : hsum (q11EdgeS005G008082E2LogY ^ 2) 6 0 = q11EdgeS005G008082E2LogH6 := by
  have hBridge1 : q11EdgeS005G008082E2LogY = N3.frac (8667862499) (283545769443) := by simp only [q11EdgeS005G008082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (283545769443 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (283545769443 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (80398203369022912530249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8667862499 : Int) * (8667862499 : Int) * (80398203369022912530249 : Int) = (75131840301570525001 : Int) * 283545769443 * 283545769443 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogY) = N3.frac (75131840301570525001) (80398203369022912530249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082E2LogY ^ 2) = (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogY) := pow_two q11EdgeS005G008082E2LogY
  have hBridge8 : (q11EdgeS005G008082E2LogY ^ 2) = N3.frac (75131840301570525001) (80398203369022912530249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G008082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G008082E2LogH5_exact : hsum (q11EdgeS005G008082E2LogY ^ 2) 5 1 = q11EdgeS005G008082E2LogH5 := by
  have hBridge1 : q11EdgeS005G008082E2LogY = N3.frac (8667862499) (283545769443) := by simp only [q11EdgeS005G008082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (283545769443 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (283545769443 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (80398203369022912530249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8667862499 : Int) * (8667862499 : Int) * (80398203369022912530249 : Int) = (75131840301570525001 : Int) * 283545769443 * 283545769443 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogY) = N3.frac (75131840301570525001) (80398203369022912530249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082E2LogY ^ 2) = (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogY) := pow_two q11EdgeS005G008082E2LogY
  have hBridge8 : (q11EdgeS005G008082E2LogY ^ 2) = N3.frac (75131840301570525001) (80398203369022912530249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (80398203369022912530249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (75131840301570525001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 80398203369022912530249 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082E2LogY ^ 2) * q11EdgeS005G008082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G008082E2LogY ^ 2) * q11EdgeS005G008082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G008082E2LogY ^ 2) * q11EdgeS005G008082E2LogH6)) = q11EdgeS005G008082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082E2LogY ^ 2) 5 0 q11EdgeS005G008082E2LogH6 q11EdgeS005G008082E2LogH5 q11EdgeS005G008082E2LogH6_exact hBridge32
theorem q11EdgeS005G008082E2LogH4_exact : hsum (q11EdgeS005G008082E2LogY ^ 2) 4 2 = q11EdgeS005G008082E2LogH4 := by
  have hBridge1 : q11EdgeS005G008082E2LogY = N3.frac (8667862499) (283545769443) := by simp only [q11EdgeS005G008082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (283545769443 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (283545769443 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (80398203369022912530249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8667862499 : Int) * (8667862499 : Int) * (80398203369022912530249 : Int) = (75131840301570525001 : Int) * 283545769443 * 283545769443 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogY) = N3.frac (75131840301570525001) (80398203369022912530249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082E2LogY ^ 2) = (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogY) := pow_two q11EdgeS005G008082E2LogY
  have hBridge8 : (q11EdgeS005G008082E2LogY ^ 2) = N3.frac (75131840301570525001) (80398203369022912530249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082E2LogH4 = N3.frac (10926622513851434229108) (98264470784361337536971) := by simp only [q11EdgeS005G008082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (80398203369022912530249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (884380237059252037832739 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (75131840301570525001 : Int) * (1 : Int) * (884380237059252037832739 : Int) = (75131840301570525001 : Int) * 80398203369022912530249 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082E2LogY ^ 2) * q11EdgeS005G008082E2LogH5) = N3.frac (75131840301570525001) (884380237059252037832739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (884380237059252037832739 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (98264470784361337536971 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 884380237059252037832739 + (75131840301570525001 : Int) * 9) * (98264470784361337536971 : Int) = (10926622513851434229108 : Int) * 9 * 884380237059252037832739 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G008082E2LogY ^ 2) * q11EdgeS005G008082E2LogH5)) = N3.frac (10926622513851434229108) (98264470784361337536971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (98264470784361337536971 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (98264470784361337536971 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10926622513851434229108 : Int) * 98264470784361337536971 = (10926622513851434229108 : Int) * 98264470784361337536971 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G008082E2LogY ^ 2) * q11EdgeS005G008082E2LogH5)) = q11EdgeS005G008082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082E2LogY ^ 2) 4 1 q11EdgeS005G008082E2LogH5 q11EdgeS005G008082E2LogH4 q11EdgeS005G008082E2LogH5_exact hBridge32
theorem q11EdgeS005G008082E2LogH3_exact : hsum (q11EdgeS005G008082E2LogY ^ 2) 3 3 = q11EdgeS005G008082E2LogH3 := by
  have hBridge1 : q11EdgeS005G008082E2LogY = N3.frac (8667862499) (283545769443) := by simp only [q11EdgeS005G008082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (283545769443 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (283545769443 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (80398203369022912530249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8667862499 : Int) * (8667862499 : Int) * (80398203369022912530249 : Int) = (75131840301570525001 : Int) * 283545769443 * 283545769443 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogY) = N3.frac (75131840301570525001) (80398203369022912530249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082E2LogY ^ 2) = (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogY) := pow_two q11EdgeS005G008082E2LogY
  have hBridge8 : (q11EdgeS005G008082E2LogY ^ 2) = N3.frac (75131840301570525001) (80398203369022912530249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082E2LogH3 = N3.frac (2635344488958238954978443064417907798708279845) (18434002780831150911387492230368108876784450151) := by simp only [q11EdgeS005G008082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082E2LogH4 = N3.frac (10926622513851434229108) (98264470784361337536971) := by simp only [q11EdgeS005G008082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (80398203369022912530249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (98264470784361337536971 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2633428968690164415912498890052586982397778593 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (75131840301570525001 : Int) * (10926622513851434229108 : Int) * (2633428968690164415912498890052586982397778593 : Int) = (273645752582077009420596337902973758643036 : Int) * 80398203369022912530249 * 98264470784361337536971 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082E2LogY ^ 2) * q11EdgeS005G008082E2LogH4) = N3.frac (273645752582077009420596337902973758643036) (2633428968690164415912498890052586982397778593) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2633428968690164415912498890052586982397778593 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (18434002780831150911387492230368108876784450151 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2633428968690164415912498890052586982397778593 + (273645752582077009420596337902973758643036 : Int) * 7) * (18434002780831150911387492230368108876784450151 : Int) = (2635344488958238954978443064417907798708279845 : Int) * 7 * 2633428968690164415912498890052586982397778593 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G008082E2LogY ^ 2) * q11EdgeS005G008082E2LogH4)) = N3.frac (2635344488958238954978443064417907798708279845) (18434002780831150911387492230368108876784450151) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18434002780831150911387492230368108876784450151 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18434002780831150911387492230368108876784450151 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2635344488958238954978443064417907798708279845 : Int) * 18434002780831150911387492230368108876784450151 = (2635344488958238954978443064417907798708279845 : Int) * 18434002780831150911387492230368108876784450151 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G008082E2LogY ^ 2) * q11EdgeS005G008082E2LogH4)) = q11EdgeS005G008082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082E2LogY ^ 2) 3 2 q11EdgeS005G008082E2LogH4 q11EdgeS005G008082E2LogH3 q11EdgeS005G008082E2LogH4_exact hBridge32
theorem q11EdgeS005G008082E2LogH2_exact : hsum (q11EdgeS005G008082E2LogY ^ 2) 2 4 = q11EdgeS005G008082E2LogH2 := by
  have hBridge1 : q11EdgeS005G008082E2LogY = N3.frac (8667862499) (283545769443) := by simp only [q11EdgeS005G008082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (283545769443 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (283545769443 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (80398203369022912530249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8667862499 : Int) * (8667862499 : Int) * (80398203369022912530249 : Int) = (75131840301570525001 : Int) * 283545769443 * 283545769443 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogY) = N3.frac (75131840301570525001) (80398203369022912530249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082E2LogY ^ 2) = (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogY) := pow_two q11EdgeS005G008082E2LogY
  have hBridge8 : (q11EdgeS005G008082E2LogY ^ 2) = N3.frac (75131840301570525001) (80398203369022912530249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082E2LogH2 = N3.frac (1483050695884816947455091420947572338139145939814546172759449004641824) (7410303522391983877351936210813306325209694738939925039234688100587995) := by simp only [q11EdgeS005G008082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082E2LogH3 = N3.frac (2635344488958238954978443064417907798708279845) (18434002780831150911387492230368108876784450151) := by simp only [q11EdgeS005G008082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (80398203369022912530249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18434002780831150911387492230368108876784450151 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1482060704478396775470387242162661265041938947787985007846937620117599 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (75131840301570525001 : Int) * (2635344488958238954978443064417907798708279845 : Int) * (1482060704478396775470387242162661265041938947787985007846937620117599 : Int) = (197998281284034396940835756982214619441398405312232982502276904845 : Int) * 80398203369022912530249 * 18434002780831150911387492230368108876784450151 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082E2LogY ^ 2) * q11EdgeS005G008082E2LogH3) = N3.frac (197998281284034396940835756982214619441398405312232982502276904845) (1482060704478396775470387242162661265041938947787985007846937620117599) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1482060704478396775470387242162661265041938947787985007846937620117599 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7410303522391983877351936210813306325209694738939925039234688100587995 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1482060704478396775470387242162661265041938947787985007846937620117599 + (197998281284034396940835756982214619441398405312232982502276904845 : Int) * 5) * (7410303522391983877351936210813306325209694738939925039234688100587995 : Int) = (1483050695884816947455091420947572338139145939814546172759449004641824 : Int) * 5 * 1482060704478396775470387242162661265041938947787985007846937620117599 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G008082E2LogY ^ 2) * q11EdgeS005G008082E2LogH3)) = N3.frac (1483050695884816947455091420947572338139145939814546172759449004641824) (7410303522391983877351936210813306325209694738939925039234688100587995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7410303522391983877351936210813306325209694738939925039234688100587995 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7410303522391983877351936210813306325209694738939925039234688100587995 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1483050695884816947455091420947572338139145939814546172759449004641824 : Int) * 7410303522391983877351936210813306325209694738939925039234688100587995 = (1483050695884816947455091420947572338139145939814546172759449004641824 : Int) * 7410303522391983877351936210813306325209694738939925039234688100587995 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G008082E2LogY ^ 2) * q11EdgeS005G008082E2LogH3)) = q11EdgeS005G008082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082E2LogY ^ 2) 2 3 q11EdgeS005G008082E2LogH3 q11EdgeS005G008082E2LogH2 q11EdgeS005G008082E2LogH3_exact hBridge32
theorem q11EdgeS005G008082E2LogH1_exact : hsum (q11EdgeS005G008082E2LogY ^ 2) 1 5 = q11EdgeS005G008082E2LogH1 := by
  have hBridge1 : q11EdgeS005G008082E2LogY = N3.frac (8667862499) (283545769443) := by simp only [q11EdgeS005G008082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (283545769443 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (283545769443 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (80398203369022912530249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8667862499 : Int) * (8667862499 : Int) * (80398203369022912530249 : Int) = (75131840301570525001 : Int) * 283545769443 * 283545769443 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogY) = N3.frac (75131840301570525001) (80398203369022912530249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082E2LogY ^ 2) = (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogY) := pow_two q11EdgeS005G008082E2LogY
  have hBridge8 : (q11EdgeS005G008082E2LogY ^ 2) = N3.frac (75131840301570525001) (80398203369022912530249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082E2LogH1 = N3.frac (198703120867861535739060299720328954927300462527319019095843930592671600323579467679683495409) (595775089619457553910321198242308405369952067513769526939979775221013207792869957790123760755) := by simp only [q11EdgeS005G008082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082E2LogH2 = N3.frac (1483050695884816947455091420947572338139145939814546172759449004641824) (7410303522391983877351936210813306325209694738939925039234688100587995) := by simp only [q11EdgeS005G008082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (80398203369022912530249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7410303522391983877351936210813306325209694738939925039234688100587995 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (595775089619457553910321198242308405369952067513769526939979775221013207792869957790123760755 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (75131840301570525001 : Int) * (1483050695884816947455091420947572338139145939814546172759449004641824 : Int) * (595775089619457553910321198242308405369952067513769526939979775221013207792869957790123760755 : Int) = (111424328042351102286566972892819803983106689395843449184005519000531059289481749642241824 : Int) * 80398203369022912530249 * 7410303522391983877351936210813306325209694738939925039234688100587995 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082E2LogY ^ 2) * q11EdgeS005G008082E2LogH2) = N3.frac (111424328042351102286566972892819803983106689395843449184005519000531059289481749642241824) (595775089619457553910321198242308405369952067513769526939979775221013207792869957790123760755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (595775089619457553910321198242308405369952067513769526939979775221013207792869957790123760755 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (595775089619457553910321198242308405369952067513769526939979775221013207792869957790123760755 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 595775089619457553910321198242308405369952067513769526939979775221013207792869957790123760755 + (111424328042351102286566972892819803983106689395843449184005519000531059289481749642241824 : Int) * 3) * (595775089619457553910321198242308405369952067513769526939979775221013207792869957790123760755 : Int) = (198703120867861535739060299720328954927300462527319019095843930592671600323579467679683495409 : Int) * 3 * 595775089619457553910321198242308405369952067513769526939979775221013207792869957790123760755 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G008082E2LogY ^ 2) * q11EdgeS005G008082E2LogH2)) = N3.frac (198703120867861535739060299720328954927300462527319019095843930592671600323579467679683495409) (595775089619457553910321198242308405369952067513769526939979775221013207792869957790123760755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (595775089619457553910321198242308405369952067513769526939979775221013207792869957790123760755 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (595775089619457553910321198242308405369952067513769526939979775221013207792869957790123760755 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (198703120867861535739060299720328954927300462527319019095843930592671600323579467679683495409 : Int) * 595775089619457553910321198242308405369952067513769526939979775221013207792869957790123760755 = (198703120867861535739060299720328954927300462527319019095843930592671600323579467679683495409 : Int) * 595775089619457553910321198242308405369952067513769526939979775221013207792869957790123760755 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G008082E2LogY ^ 2) * q11EdgeS005G008082E2LogH2)) = q11EdgeS005G008082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082E2LogY ^ 2) 1 4 q11EdgeS005G008082E2LogH2 q11EdgeS005G008082E2LogH1 q11EdgeS005G008082E2LogH2_exact hBridge32
theorem q11EdgeS005G008082E2LogH0_exact : hsum (q11EdgeS005G008082E2LogY ^ 2) 0 6 = q11EdgeS005G008082E2LogH0 := by
  have hBridge1 : q11EdgeS005G008082E2LogY = N3.frac (8667862499) (283545769443) := by simp only [q11EdgeS005G008082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (283545769443 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (283545769443 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (80398203369022912530249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8667862499 : Int) * (8667862499 : Int) * (80398203369022912530249 : Int) = (75131840301570525001 : Int) * 283545769443 * 283545769443 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogY) = N3.frac (75131840301570525001) (80398203369022912530249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082E2LogY ^ 2) = (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogY) := pow_two q11EdgeS005G008082E2LogY
  have hBridge8 : (q11EdgeS005G008082E2LogY ^ 2) = N3.frac (75131840301570525001) (80398203369022912530249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082E2LogH0 = N3.frac (47914175748567467792032550913769760636557551989116062809941707174227959215707460680750558445469396533028759479798404) (47899246817422999953507791391499818297639530822723686615498007559475953509373414180364798592293980547456752576577995) := by simp only [q11EdgeS005G008082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082E2LogH1 = N3.frac (198703120867861535739060299720328954927300462527319019095843930592671600323579467679683495409) (595775089619457553910321198242308405369952067513769526939979775221013207792869957790123760755) := by simp only [q11EdgeS005G008082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (80398203369022912530249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (595775089619457553910321198242308405369952067513769526939979775221013207792869957790123760755 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (47899246817422999953507791391499818297639530822723686615498007559475953509373414180364798592293980547456752576577995 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (75131840301570525001 : Int) * (198703120867861535739060299720328954927300462527319019095843930592671600323579467679683495409 : Int) * (47899246817422999953507791391499818297639530822723686615498007559475953509373414180364798592293980547456752576577995 : Int) = (14928931144467838524759522269942338918021166392376194443699614752005706334046500385759853175415985572006903220409 : Int) * 80398203369022912530249 * 595775089619457553910321198242308405369952067513769526939979775221013207792869957790123760755 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082E2LogY ^ 2) * q11EdgeS005G008082E2LogH1) = N3.frac (14928931144467838524759522269942338918021166392376194443699614752005706334046500385759853175415985572006903220409) (47899246817422999953507791391499818297639530822723686615498007559475953509373414180364798592293980547456752576577995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (47899246817422999953507791391499818297639530822723686615498007559475953509373414180364798592293980547456752576577995 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (47899246817422999953507791391499818297639530822723686615498007559475953509373414180364798592293980547456752576577995 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 47899246817422999953507791391499818297639530822723686615498007559475953509373414180364798592293980547456752576577995 + (14928931144467838524759522269942338918021166392376194443699614752005706334046500385759853175415985572006903220409 : Int) * 1) * (47899246817422999953507791391499818297639530822723686615498007559475953509373414180364798592293980547456752576577995 : Int) = (47914175748567467792032550913769760636557551989116062809941707174227959215707460680750558445469396533028759479798404 : Int) * 1 * 47899246817422999953507791391499818297639530822723686615498007559475953509373414180364798592293980547456752576577995 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G008082E2LogY ^ 2) * q11EdgeS005G008082E2LogH1)) = N3.frac (47914175748567467792032550913769760636557551989116062809941707174227959215707460680750558445469396533028759479798404) (47899246817422999953507791391499818297639530822723686615498007559475953509373414180364798592293980547456752576577995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47899246817422999953507791391499818297639530822723686615498007559475953509373414180364798592293980547456752576577995 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (47899246817422999953507791391499818297639530822723686615498007559475953509373414180364798592293980547456752576577995 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (47914175748567467792032550913769760636557551989116062809941707174227959215707460680750558445469396533028759479798404 : Int) * 47899246817422999953507791391499818297639530822723686615498007559475953509373414180364798592293980547456752576577995 = (47914175748567467792032550913769760636557551989116062809941707174227959215707460680750558445469396533028759479798404 : Int) * 47899246817422999953507791391499818297639530822723686615498007559475953509373414180364798592293980547456752576577995 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G008082E2LogY ^ 2) * q11EdgeS005G008082E2LogH1)) = q11EdgeS005G008082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082E2LogY ^ 2) 0 5 q11EdgeS005G008082E2LogH1 q11EdgeS005G008082E2LogH0 q11EdgeS005G008082E2LogH1_exact hBridge32
theorem q11EdgeS005G008082E2LogP0_exact : (q11EdgeS005G008082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G008082E2LogP0 := by
  have hBridge1 : q11EdgeS005G008082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G008082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G008082E2LogP1_exact : (q11EdgeS005G008082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G008082E2LogP1 := by
  have hBridge1 : q11EdgeS005G008082E2LogP1 = N3.frac (75131840301570525001) (80398203369022912530249) := by simp only [q11EdgeS005G008082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082E2LogY = N3.frac (8667862499) (283545769443) := by simp only [q11EdgeS005G008082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (283545769443 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (283545769443 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (80398203369022912530249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8667862499 : Int) * (8667862499 : Int) * (80398203369022912530249 : Int) = (75131840301570525001 : Int) * 283545769443 * 283545769443 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogY) = N3.frac (75131840301570525001) (80398203369022912530249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082E2LogY ^ 2) = (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogY) := pow_two q11EdgeS005G008082E2LogY
  have hBridge10 : (q11EdgeS005G008082E2LogY ^ 2) = N3.frac (75131840301570525001) (80398203369022912530249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (80398203369022912530249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (80398203369022912530249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (75131840301570525001 : Int) * (80398203369022912530249 : Int) = (75131840301570525001 : Int) * 1 * 80398203369022912530249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082E2LogP0 * (q11EdgeS005G008082E2LogY ^ 2)) = N3.frac (75131840301570525001) (80398203369022912530249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (80398203369022912530249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (80398203369022912530249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (75131840301570525001 : Int) * 80398203369022912530249 = (75131840301570525001 : Int) * 80398203369022912530249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082E2LogP0 * (q11EdgeS005G008082E2LogY ^ 2)) = q11EdgeS005G008082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082E2LogY ^ 2) 0 q11EdgeS005G008082E2LogP0 q11EdgeS005G008082E2LogP1 q11EdgeS005G008082E2LogP0_exact hBridge19
theorem q11EdgeS005G008082E2LogP2_exact : (q11EdgeS005G008082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G008082E2LogP2 := by
  have hBridge1 : q11EdgeS005G008082E2LogP2 = N3.frac (5644793427100696957127045229378766050001) (6463871104966767202694315457401804411340002001) := by simp only [q11EdgeS005G008082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082E2LogP1 = N3.frac (75131840301570525001) (80398203369022912530249) := by simp only [q11EdgeS005G008082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082E2LogY = N3.frac (8667862499) (283545769443) := by simp only [q11EdgeS005G008082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (283545769443 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (283545769443 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (80398203369022912530249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8667862499 : Int) * (8667862499 : Int) * (80398203369022912530249 : Int) = (75131840301570525001 : Int) * 283545769443 * 283545769443 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogY) = N3.frac (75131840301570525001) (80398203369022912530249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082E2LogY ^ 2) = (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogY) := pow_two q11EdgeS005G008082E2LogY
  have hBridge10 : (q11EdgeS005G008082E2LogY ^ 2) = N3.frac (75131840301570525001) (80398203369022912530249) := hBridge9.trans hBridge8
  have hInt11 : (80398203369022912530249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (80398203369022912530249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6463871104966767202694315457401804411340002001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (75131840301570525001 : Int) * (75131840301570525001 : Int) * (6463871104966767202694315457401804411340002001 : Int) = (5644793427100696957127045229378766050001 : Int) * 80398203369022912530249 * 80398203369022912530249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082E2LogP1 * (q11EdgeS005G008082E2LogY ^ 2)) = N3.frac (5644793427100696957127045229378766050001) (6463871104966767202694315457401804411340002001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6463871104966767202694315457401804411340002001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6463871104966767202694315457401804411340002001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5644793427100696957127045229378766050001 : Int) * 6463871104966767202694315457401804411340002001 = (5644793427100696957127045229378766050001 : Int) * 6463871104966767202694315457401804411340002001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082E2LogP1 * (q11EdgeS005G008082E2LogY ^ 2)) = q11EdgeS005G008082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082E2LogY ^ 2) 1 q11EdgeS005G008082E2LogP1 q11EdgeS005G008082E2LogP2 q11EdgeS005G008082E2LogP1_exact hBridge19
theorem q11EdgeS005G008082E2LogP3_exact : (q11EdgeS005G008082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G008082E2LogP3 := by
  have hBridge1 : q11EdgeS005G008082E2LogP3 = N3.frac (424103718300284545004307224500254968745734078620356586575001) (519683623648268999190915006992102002027692877795786950803471633028249) := by simp only [q11EdgeS005G008082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082E2LogP2 = N3.frac (5644793427100696957127045229378766050001) (6463871104966767202694315457401804411340002001) := by simp only [q11EdgeS005G008082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082E2LogY = N3.frac (8667862499) (283545769443) := by simp only [q11EdgeS005G008082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (283545769443 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (283545769443 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (80398203369022912530249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8667862499 : Int) * (8667862499 : Int) * (80398203369022912530249 : Int) = (75131840301570525001 : Int) * 283545769443 * 283545769443 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogY) = N3.frac (75131840301570525001) (80398203369022912530249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082E2LogY ^ 2) = (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogY) := pow_two q11EdgeS005G008082E2LogY
  have hBridge10 : (q11EdgeS005G008082E2LogY ^ 2) = N3.frac (75131840301570525001) (80398203369022912530249) := hBridge9.trans hBridge8
  have hInt11 : (6463871104966767202694315457401804411340002001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (80398203369022912530249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (519683623648268999190915006992102002027692877795786950803471633028249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5644793427100696957127045229378766050001 : Int) * (75131840301570525001 : Int) * (519683623648268999190915006992102002027692877795786950803471633028249 : Int) = (424103718300284545004307224500254968745734078620356586575001 : Int) * 6463871104966767202694315457401804411340002001 * 80398203369022912530249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082E2LogP2 * (q11EdgeS005G008082E2LogY ^ 2)) = N3.frac (424103718300284545004307224500254968745734078620356586575001) (519683623648268999190915006992102002027692877795786950803471633028249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (519683623648268999190915006992102002027692877795786950803471633028249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (519683623648268999190915006992102002027692877795786950803471633028249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (424103718300284545004307224500254968745734078620356586575001 : Int) * 519683623648268999190915006992102002027692877795786950803471633028249 = (424103718300284545004307224500254968745734078620356586575001 : Int) * 519683623648268999190915006992102002027692877795786950803471633028249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082E2LogP2 * (q11EdgeS005G008082E2LogY ^ 2)) = q11EdgeS005G008082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082E2LogY ^ 2) 2 q11EdgeS005G008082E2LogP2 q11EdgeS005G008082E2LogP3 q11EdgeS005G008082E2LogP2_exact hBridge19
theorem q11EdgeS005G008082E2LogP4_exact : (q11EdgeS005G008082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G008082E2LogP4 := by
  have hBridge1 : q11EdgeS005G008082E2LogP4 = N3.frac (31863692834639231372429431306632577769848554260461924374177068711091360032100001) (41781629661624295988516032084525524532438196942524096694492088132382744442616854182684004001) := by simp only [q11EdgeS005G008082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082E2LogP3 = N3.frac (424103718300284545004307224500254968745734078620356586575001) (519683623648268999190915006992102002027692877795786950803471633028249) := by simp only [q11EdgeS005G008082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082E2LogY = N3.frac (8667862499) (283545769443) := by simp only [q11EdgeS005G008082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (283545769443 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (283545769443 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (80398203369022912530249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8667862499 : Int) * (8667862499 : Int) * (80398203369022912530249 : Int) = (75131840301570525001 : Int) * 283545769443 * 283545769443 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogY) = N3.frac (75131840301570525001) (80398203369022912530249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082E2LogY ^ 2) = (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogY) := pow_two q11EdgeS005G008082E2LogY
  have hBridge10 : (q11EdgeS005G008082E2LogY ^ 2) = N3.frac (75131840301570525001) (80398203369022912530249) := hBridge9.trans hBridge8
  have hInt11 : (519683623648268999190915006992102002027692877795786950803471633028249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (80398203369022912530249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (41781629661624295988516032084525524532438196942524096694492088132382744442616854182684004001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (424103718300284545004307224500254968745734078620356586575001 : Int) * (75131840301570525001 : Int) * (41781629661624295988516032084525524532438196942524096694492088132382744442616854182684004001 : Int) = (31863692834639231372429431306632577769848554260461924374177068711091360032100001 : Int) * 519683623648268999190915006992102002027692877795786950803471633028249 * 80398203369022912530249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082E2LogP3 * (q11EdgeS005G008082E2LogY ^ 2)) = N3.frac (31863692834639231372429431306632577769848554260461924374177068711091360032100001) (41781629661624295988516032084525524532438196942524096694492088132382744442616854182684004001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41781629661624295988516032084525524532438196942524096694492088132382744442616854182684004001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (41781629661624295988516032084525524532438196942524096694492088132382744442616854182684004001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (31863692834639231372429431306632577769848554260461924374177068711091360032100001 : Int) * 41781629661624295988516032084525524532438196942524096694492088132382744442616854182684004001 = (31863692834639231372429431306632577769848554260461924374177068711091360032100001 : Int) * 41781629661624295988516032084525524532438196942524096694492088132382744442616854182684004001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082E2LogP3 * (q11EdgeS005G008082E2LogY ^ 2)) = q11EdgeS005G008082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082E2LogY ^ 2) 3 q11EdgeS005G008082E2LogP3 q11EdgeS005G008082E2LogP4 q11EdgeS005G008082E2LogP3_exact hBridge19
theorem q11EdgeS005G008082E2LogP5_exact : (q11EdgeS005G008082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G008082E2LogP5 := by
  have hBridge1 : q11EdgeS005G008082E2LogP5 = N3.frac (2393977881470411765809103327635563127756870294391533884761109488362059265853203975687345514102625001) (3359167958624470126609637318364922322172122940814388411995964166508703233124888786674933927251785648782681349526249) := by simp only [q11EdgeS005G008082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082E2LogP4 = N3.frac (31863692834639231372429431306632577769848554260461924374177068711091360032100001) (41781629661624295988516032084525524532438196942524096694492088132382744442616854182684004001) := by simp only [q11EdgeS005G008082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082E2LogY = N3.frac (8667862499) (283545769443) := by simp only [q11EdgeS005G008082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (283545769443 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (283545769443 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (80398203369022912530249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8667862499 : Int) * (8667862499 : Int) * (80398203369022912530249 : Int) = (75131840301570525001 : Int) * 283545769443 * 283545769443 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogY) = N3.frac (75131840301570525001) (80398203369022912530249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082E2LogY ^ 2) = (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogY) := pow_two q11EdgeS005G008082E2LogY
  have hBridge10 : (q11EdgeS005G008082E2LogY ^ 2) = N3.frac (75131840301570525001) (80398203369022912530249) := hBridge9.trans hBridge8
  have hInt11 : (41781629661624295988516032084525524532438196942524096694492088132382744442616854182684004001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (80398203369022912530249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3359167958624470126609637318364922322172122940814388411995964166508703233124888786674933927251785648782681349526249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31863692834639231372429431306632577769848554260461924374177068711091360032100001 : Int) * (75131840301570525001 : Int) * (3359167958624470126609637318364922322172122940814388411995964166508703233124888786674933927251785648782681349526249 : Int) = (2393977881470411765809103327635563127756870294391533884761109488362059265853203975687345514102625001 : Int) * 41781629661624295988516032084525524532438196942524096694492088132382744442616854182684004001 * 80398203369022912530249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082E2LogP4 * (q11EdgeS005G008082E2LogY ^ 2)) = N3.frac (2393977881470411765809103327635563127756870294391533884761109488362059265853203975687345514102625001) (3359167958624470126609637318364922322172122940814388411995964166508703233124888786674933927251785648782681349526249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3359167958624470126609637318364922322172122940814388411995964166508703233124888786674933927251785648782681349526249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3359167958624470126609637318364922322172122940814388411995964166508703233124888786674933927251785648782681349526249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2393977881470411765809103327635563127756870294391533884761109488362059265853203975687345514102625001 : Int) * 3359167958624470126609637318364922322172122940814388411995964166508703233124888786674933927251785648782681349526249 = (2393977881470411765809103327635563127756870294391533884761109488362059265853203975687345514102625001 : Int) * 3359167958624470126609637318364922322172122940814388411995964166508703233124888786674933927251785648782681349526249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082E2LogP4 * (q11EdgeS005G008082E2LogY ^ 2)) = q11EdgeS005G008082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082E2LogY ^ 2) 4 q11EdgeS005G008082E2LogP4 q11EdgeS005G008082E2LogP5 q11EdgeS005G008082E2LogP4_exact hBridge19
theorem q11EdgeS005G008082E2LogP6_exact : (q11EdgeS005G008082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G008082E2LogP6 := by
  have hBridge1 : q11EdgeS005G008082E2LogP6 = N3.frac (179863963876127108078700847818081459284641622294894631348766415779188920705189096961532888336249391675142710943798150001) (270071068688195693776490254349442363588754033543992854119274442777387593848673676782149733290946364190963855328451736182181229322032006001) := by simp only [q11EdgeS005G008082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082E2LogP5 = N3.frac (2393977881470411765809103327635563127756870294391533884761109488362059265853203975687345514102625001) (3359167958624470126609637318364922322172122940814388411995964166508703233124888786674933927251785648782681349526249) := by simp only [q11EdgeS005G008082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082E2LogY = N3.frac (8667862499) (283545769443) := by simp only [q11EdgeS005G008082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (283545769443 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (283545769443 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (80398203369022912530249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8667862499 : Int) * (8667862499 : Int) * (80398203369022912530249 : Int) = (75131840301570525001 : Int) * 283545769443 * 283545769443 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogY) = N3.frac (75131840301570525001) (80398203369022912530249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082E2LogY ^ 2) = (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogY) := pow_two q11EdgeS005G008082E2LogY
  have hBridge10 : (q11EdgeS005G008082E2LogY ^ 2) = N3.frac (75131840301570525001) (80398203369022912530249) := hBridge9.trans hBridge8
  have hInt11 : (3359167958624470126609637318364922322172122940814388411995964166508703233124888786674933927251785648782681349526249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (80398203369022912530249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (270071068688195693776490254349442363588754033543992854119274442777387593848673676782149733290946364190963855328451736182181229322032006001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2393977881470411765809103327635563127756870294391533884761109488362059265853203975687345514102625001 : Int) * (75131840301570525001 : Int) * (270071068688195693776490254349442363588754033543992854119274442777387593848673676782149733290946364190963855328451736182181229322032006001 : Int) = (179863963876127108078700847818081459284641622294894631348766415779188920705189096961532888336249391675142710943798150001 : Int) * 3359167958624470126609637318364922322172122940814388411995964166508703233124888786674933927251785648782681349526249 * 80398203369022912530249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082E2LogP5 * (q11EdgeS005G008082E2LogY ^ 2)) = N3.frac (179863963876127108078700847818081459284641622294894631348766415779188920705189096961532888336249391675142710943798150001) (270071068688195693776490254349442363588754033543992854119274442777387593848673676782149733290946364190963855328451736182181229322032006001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (270071068688195693776490254349442363588754033543992854119274442777387593848673676782149733290946364190963855328451736182181229322032006001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (270071068688195693776490254349442363588754033543992854119274442777387593848673676782149733290946364190963855328451736182181229322032006001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (179863963876127108078700847818081459284641622294894631348766415779188920705189096961532888336249391675142710943798150001 : Int) * 270071068688195693776490254349442363588754033543992854119274442777387593848673676782149733290946364190963855328451736182181229322032006001 = (179863963876127108078700847818081459284641622294894631348766415779188920705189096961532888336249391675142710943798150001 : Int) * 270071068688195693776490254349442363588754033543992854119274442777387593848673676782149733290946364190963855328451736182181229322032006001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082E2LogP5 * (q11EdgeS005G008082E2LogY ^ 2)) = q11EdgeS005G008082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082E2LogY ^ 2) 5 q11EdgeS005G008082E2LogP5 q11EdgeS005G008082E2LogP6 q11EdgeS005G008082E2LogP5_exact hBridge19
def q11EdgeS005G008082E2LogPositive : QI := ⟨((414683728099 : Rat) / 549755813888), ((103670932025 : Rat) / 137438953472)⟩
theorem q11EdgeS005G008082E2LogPositive_exact : logPos q11EdgeS005G008082E2LogArgument q11EdgeS005G008082E2LogK = q11EdgeS005G008082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G008082E2LogArgument q11EdgeS005G008082E2LogK q11EdgeS005G008082E2LogDown q11EdgeS005G008082E2LogUp q11EdgeS005G008082E2LogY q11EdgeS005G008082E2LogH0 q11EdgeS005G008082E2LogP6 q11EdgeS005G008082E2LogPositive
    q11EdgeS005G008082E2LogDown_exact q11EdgeS005G008082E2LogUp_exact q11EdgeS005G008082E2LogY_exact q11EdgeS005G008082E2LogH0_exact q11EdgeS005G008082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082E2LogDown = N3.frac (146106815971) (137438953472) := by simp only [q11EdgeS005G008082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G008082E2LogUp = N3.frac (1168854527769) (1099511627776) := by simp only [q11EdgeS005G008082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G008082E2LogY = N3.frac (8667862499) (283545769443) := by simp only [q11EdgeS005G008082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G008082E2LogH0 = N3.frac (47914175748567467792032550913769760636557551989116062809941707174227959215707460680750558445469396533028759479798404) (47899246817422999953507791391499818297639530822723686615498007559475953509373414180364798592293980547456752576577995) := by simp only [q11EdgeS005G008082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G008082E2LogP6 = N3.frac (179863963876127108078700847818081459284641622294894631348766415779188920705189096961532888336249391675142710943798150001) (270071068688195693776490254349442363588754033543992854119274442777387593848673676782149733290946364190963855328451736182181229322032006001) := by simp only [q11EdgeS005G008082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (146106815971 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G008082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (283545769443 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 283545769443 ≤ (8667862499 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G008082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (283545769443 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (47899246817422999953507791391499818297639530822723686615498007559475953509373414180364798592293980547456752576577995 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (13581628794586373460222719936998347628998891157782702550372983042085039823671380836579463999283719964785899286091880372177206785 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8667862499 : Int) * (47914175748567467792032550913769760636557551989116062809941707174227959215707460680750558445469396533028759479798404 : Int) * (13581628794586373460222719936998347628998891157782702550372983042085039823671380836579463999283719964785899286091880372177206785 : Int) = (415313487141503207045949279052773090941823573341701976988822287991529786963132150189194776722791918660800599183435334111651596 : Int) * 283545769443 * 47899246817422999953507791391499818297639530822723686615498007559475953509373414180364798592293980547456752576577995 := by decide +kernel
  have hBridge21 : (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogH0) = N3.frac (415313487141503207045949279052773090941823573341701976988822287991529786963132150189194776722791918660800599183435334111651596) (13581628794586373460222719936998347628998891157782702550372983042085039823671380836579463999283719964785899286091880372177206785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (13581628794586373460222719936998347628998891157782702550372983042085039823671380836579463999283719964785899286091880372177206785 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (13581628794586373460222719936998347628998891157782702550372983042085039823671380836579463999283719964785899286091880372177206785 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (415313487141503207045949279052773090941823573341701976988822287991529786963132150189194776722791918660800599183435334111651596 : Int) * (13581628794586373460222719936998347628998891157782702550372983042085039823671380836579463999283719964785899286091880372177206785 : Int) = (830626974283006414091898558105546181883647146683403953977644575983059573926264300378389553445583837321601198366870668223303192 : Int) * 1 * 13581628794586373460222719936998347628998891157782702550372983042085039823671380836579463999283719964785899286091880372177206785 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogH0)) = N3.frac (830626974283006414091898558105546181883647146683403953977644575983059573926264300378389553445583837321601198366870668223303192) (13581628794586373460222719936998347628998891157782702550372983042085039823671380836579463999283719964785899286091880372177206785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (283545769443 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (270071068688195693776490254349442363588754033543992854119274442777387593848673676782149733290946364190963855328451736182181229322032006001 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (76577508975487752643214135633503412381753829262901286011743323974199439259264551388214530413618619420170148546907583025665819894187198373826338427443 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8667862499 : Int) * (179863963876127108078700847818081459284641622294894631348766415779188920705189096961532888336249391675142710943798150001 : Int) * (76577508975487752643214135633503412381753829262901286011743323974199439259264551388214530413618619420170148546907583025665819894187198373826338427443 : Int) = (1559036107403372841472691019441854255060540484544439494224402205243073510416793208256545768364930604412532294662944881019244712499 : Int) * 283545769443 * 270071068688195693776490254349442363588754033543992854119274442777387593848673676782149733290946364190963855328451736182181229322032006001 := by decide +kernel
  have hBridge31 : (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogP6) = N3.frac (1559036107403372841472691019441854255060540484544439494224402205243073510416793208256545768364930604412532294662944881019244712499) (76577508975487752643214135633503412381753829262901286011743323974199439259264551388214530413618619420170148546907583025665819894187198373826338427443) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (283545769443 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (283545769443 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (80398203369022912530249 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (8667862499 : Int) * (8667862499 : Int) * (80398203369022912530249 : Int) = (75131840301570525001 : Int) * 283545769443 * 283545769443 := by decide +kernel
  have hBridge36 : (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogY) = N3.frac (75131840301570525001) (80398203369022912530249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G008082E2LogY ^ 2) = (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogY) := pow_two q11EdgeS005G008082E2LogY
  have hBridge38 : (q11EdgeS005G008082E2LogY ^ 2) = N3.frac (75131840301570525001) (80398203369022912530249) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (80398203369022912530249 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (80398203369022912530249 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 80398203369022912530249 - (75131840301570525001 : Int) * 1) * (80398203369022912530249 : Int) = (80323071528721342005248 : Int) * 1 * 80398203369022912530249 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G008082E2LogY ^ 2)) = N3.frac (80323071528721342005248) (80398203369022912530249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (76577508975487752643214135633503412381753829262901286011743323974199439259264551388214530413618619420170148546907583025665819894187198373826338427443 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (80398203369022912530249 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (76505947560755253862747806017601574741350951742100903189887211679626198446756936914857519553847249937389386731055398628092741086509759018148231643136 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (80323071528721342005248 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1559036107403372841472691019441854255060540484544439494224402205243073510416793208256545768364930604412532294662944881019244712499 : Int) * 80398203369022912530249 * (76505947560755253862747806017601574741350951742100903189887211679626198446756936914857519553847249937389386731055398628092741086509759018148231643136 : Int) = (1559036107403372841472691019441854255060540484544439494224402205243073510416793208256545768364930604412532294662944881019244712499 : Int) * 76577508975487752643214135633503412381753829262901286011743323974199439259264551388214530413618619420170148546907583025665819894187198373826338427443 * (80323071528721342005248 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogP6) / ((1 : Rat) - (q11EdgeS005G008082E2LogY ^ 2))) = N3.frac (1559036107403372841472691019441854255060540484544439494224402205243073510416793208256545768364930604412532294662944881019244712499) (76505947560755253862747806017601574741350951742100903189887211679626198446756936914857519553847249937389386731055398628092741086509759018148231643136) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (76505947560755253862747806017601574741350951742100903189887211679626198446756936914857519553847249937389386731055398628092741086509759018148231643136 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (38252973780377626931373903008800787370675475871050451594943605839813099223378468457428759776923624968694693365527699314046370543254879509074115821568 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (1559036107403372841472691019441854255060540484544439494224402205243073510416793208256545768364930604412532294662944881019244712499 : Int) * (38252973780377626931373903008800787370675475871050451594943605839813099223378468457428759776923624968694693365527699314046370543254879509074115821568 : Int) = (1559036107403372841472691019441854255060540484544439494224402205243073510416793208256545768364930604412532294662944881019244712499 : Int) * 1 * 76505947560755253862747806017601574741350951742100903189887211679626198446756936914857519553847249937389386731055398628092741086509759018148231643136 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogP6) / ((1 : Rat) - (q11EdgeS005G008082E2LogY ^ 2)))) = N3.frac (1559036107403372841472691019441854255060540484544439494224402205243073510416793208256545768364930604412532294662944881019244712499) (38252973780377626931373903008800787370675475871050451594943605839813099223378468457428759776923624968694693365527699314046370543254879509074115821568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G008082E2LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G008082E2LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G008082E2LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G008082E2LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1168854527769 : Int) * 137438953472 - (146106815971 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge70 : (q11EdgeS005G008082E2LogUp - q11EdgeS005G008082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1168854527768 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (146106815971 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 137438953472 * (1168854527768 : Int) = (1 : Int) * 1099511627776 * (146106815971 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G008082E2LogUp - q11EdgeS005G008082E2LogDown) / q11EdgeS005G008082E2LogDown) = N3.frac (1) (1168854527768) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (13581628794586373460222719936998347628998891157782702550372983042085039823671380836579463999283719964785899286091880372177206785 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (38252973780377626931373903008800787370675475871050451594943605839813099223378468457428759776923624968694693365527699314046370543254879509074115821568 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (14727394905445386368578952658388303137710058210354423864053288248328043201000710356110072514115595612947456945728164235907852659153128610993534591303680 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((830626974283006414091898558105546181883647146683403953977644575983059573926264300378389553445583837321601198366870668223303192 : Int) * 38252973780377626931373903008800787370675475871050451594943605839813099223378468457428759776923624968694693365527699314046370543254879509074115821568 - (1559036107403372841472691019441854255060540484544439494224402205243073510416793208256545768364930604412532294662944881019244712499 : Int) * 13581628794586373460222719936998347628998891157782702550372983042085039823671380836579463999283719964785899286091880372177206785) * (14727394905445386368578952658388303137710058210354423864053288248328043201000710356110072514115595612947456945728164235907852659153128610993534591303680 : Int) = (900699883231760641756359059244311228272350975371250294836072628920968604802672909210733145465648216899668672247982197939317439808219667096044834234701 : Int) * 13581628794586373460222719936998347628998891157782702550372983042085039823671380836579463999283719964785899286091880372177206785 * 38252973780377626931373903008800787370675475871050451594943605839813099223378468457428759776923624968694693365527699314046370543254879509074115821568 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogP6) / ((1 : Rat) - (q11EdgeS005G008082E2LogY ^ 2))))) = N3.frac (900699883231760641756359059244311228272350975371250294836072628920968604802672909210733145465648216899668672247982197939317439808219667096044834234701) (14727394905445386368578952658388303137710058210354423864053288248328043201000710356110072514115595612947456945728164235907852659153128610993534591303680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G008082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (14727394905445386368578952658388303137710058210354423864053288248328043201000710356110072514115595612947456945728164235907852659153128610993534591303680 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1404513826889551770074744478072004617472654171977465044408158135254673309421607051478392840777930794996972746441666053381715074458420621013024768000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((900699883231760641756359059244311228272350975371250294836072628920968604802672909210733145465648216899668672247982197939317439808219667096044834234701 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 14727394905445386368578952658388303137710058210354423864053288248328043201000710356110072514115595612947456945728164235907852659153128610993534591303680) * (1404513826889551770074744478072004617472654171977465044408158135254673309421607051478392840777930794996972746441666053381715074458420621013024768000000000000000000000 : Int) = (1059432233708775762976004317293998961072565325021068239417963208367231244705278830876132160435603553815968916697309859797930045109036244498546139878813693059580968381 : Int) * 14727394905445386368578952658388303137710058210354423864053288248328043201000710356110072514115595612947456945728164235907852659153128610993534591303680 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogP6) / ((1 : Rat) - (q11EdgeS005G008082E2LogY ^ 2))))) + ((q11EdgeS005G008082E2LogK : Rat) * L2.lo)) = N3.frac (1059432233708775762976004317293998961072565325021068239417963208367231244705278830876132160435603553815968916697309859797930045109036244498546139878813693059580968381) (1404513826889551770074744478072004617472654171977465044408158135254673309421607051478392840777930794996972746441666053381715074458420621013024768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (13581628794586373460222719936998347628998891157782702550372983042085039823671380836579463999283719964785899286091880372177206785 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (38252973780377626931373903008800787370675475871050451594943605839813099223378468457428759776923624968694693365527699314046370543254879509074115821568 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (14727394905445386368578952658388303137710058210354423864053288248328043201000710356110072514115595612947456945728164235907852659153128610993534591303680 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((830626974283006414091898558105546181883647146683403953977644575983059573926264300378389553445583837321601198366870668223303192 : Int) * 38252973780377626931373903008800787370675475871050451594943605839813099223378468457428759776923624968694693365527699314046370543254879509074115821568 + (1559036107403372841472691019441854255060540484544439494224402205243073510416793208256545768364930604412532294662944881019244712499 : Int) * 13581628794586373460222719936998347628998891157782702550372983042085039823671380836579463999283719964785899286091880372177206785) * (14727394905445386368578952658388303137710058210354423864053288248328043201000710356110072514115595612947456945728164235907852659153128610993534591303680 : Int) = (900699883231760642956816861944908316206323060341478071232688802020187015355462607247899748486578987257208913888978763336967306698687225480863262858931 : Int) * 13581628794586373460222719936998347628998891157782702550372983042085039823671380836579463999283719964785899286091880372177206785 * 38252973780377626931373903008800787370675475871050451594943605839813099223378468457428759776923624968694693365527699314046370543254879509074115821568 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogP6) / ((1 : Rat) - (q11EdgeS005G008082E2LogY ^ 2))))) = N3.frac (900699883231760642956816861944908316206323060341478071232688802020187015355462607247899748486578987257208913888978763336967306698687225480863262858931) (14727394905445386368578952658388303137710058210354423864053288248328043201000710356110072514115595612947456945728164235907852659153128610993534591303680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (14727394905445386368578952658388303137710058210354423864053288248328043201000710356110072514115595612947456945728164235907852659153128610993534591303680 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1168854527768 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (14727394905445386368578952658388303137710058210354423864053288248328043201000710356110072514115595612947456945728164235907852659153128610993534591303680 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((900699883231760642956816861944908316206323060341478071232688802020187015355462607247899748486578987257208913888978763336967306698687225480863262858931 : Int) * 1168854527768 + (1 : Int) * 14727394905445386368578952658388303137710058210354423864053288248328043201000710356110072514115595612947456945728164235907852659153128610993534591303680) * (14727394905445386368578952658388303137710058210354423864053288248328043201000710356110072514115595612947456945728164235907852659153128610993534591303680 : Int) = (900699883244360495680635503130430487031527278371557377041163903219110130385289660189701404952941289627749629938557948497321611450210634355835392384691 : Int) * 14727394905445386368578952658388303137710058210354423864053288248328043201000710356110072514115595612947456945728164235907852659153128610993534591303680 * 1168854527768 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogP6) / ((1 : Rat) - (q11EdgeS005G008082E2LogY ^ 2))))) + ((q11EdgeS005G008082E2LogUp - q11EdgeS005G008082E2LogDown) / q11EdgeS005G008082E2LogDown)) = N3.frac (900699883244360495680635503130430487031527278371557377041163903219110130385289660189701404952941289627749629938557948497321611450210634355835392384691) (14727394905445386368578952658388303137710058210354423864053288248328043201000710356110072514115595612947456945728164235907852659153128610993534591303680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G008082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (14727394905445386368578952658388303137710058210354423864053288248328043201000710356110072514115595612947456945728164235907852659153128610993534591303680 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1404513826889551770074744478072004617472654171977465044408158135254673309421607051478392840777930794996972746441666053381715074458420621013024768000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((900699883244360495680635503130430487031527278371557377041163903219110130385289660189701404952941289627749629938557948497321611450210634355835392384691 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 14727394905445386368578952658388303137710058210354423864053288248328043201000710356110072514115595612947456945728164235907852659153128610993534591303680) * (1404513826889551770074744478072004617472654171977465044408158135254673309421607051478392840777930794996972746441666053381715074458420621013024768000000000000000000000 : Int) = (1059432233709977378685214125528362959974672111334954441786012957027175392716168841636181627778771219591667676749484556355065782393479063282849653482896098971121336899 : Int) * 14727394905445386368578952658388303137710058210354423864053288248328043201000710356110072514115595612947456945728164235907852659153128610993534591303680 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogP6) / ((1 : Rat) - (q11EdgeS005G008082E2LogY ^ 2))))) + ((q11EdgeS005G008082E2LogUp - q11EdgeS005G008082E2LogDown) / q11EdgeS005G008082E2LogDown)) + ((q11EdgeS005G008082E2LogK : Rat) * L2.hi)) = N3.frac (1059432233709977378685214125528362959974672111334954441786012957027175392716168841636181627778771219591667676749484556355065782393479063282849653482896098971121336899) (1404513826889551770074744478072004617472654171977465044408158135254673309421607051478392840777930794996972746441666053381715074458420621013024768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1404513826889551770074744478072004617472654171977465044408158135254673309421607051478392840777930794996972746441666053381715074458420621013024768000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (829367456198 : Int) * 1404513826889551770074744478072004617472654171977465044408158135254673309421607051478392840777930794996972746441666053381715074458420621013024768000000000000000000000 ≤ (1059432233708775762976004317293998961072565325021068239417963208367231244705278830876132160435603553815968916697309859797930045109036244498546139878813693059580968381 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (1059432233708775762976004317293998961072565325021068239417963208367231244705278830876132160435603553815968916697309859797930045109036244498546139878813693059580968381 : Int) * 1099511627776 < ((829367456198 : Int)+1) * 1404513826889551770074744478072004617472654171977465044408158135254673309421607051478392840777930794996972746441666053381715074458420621013024768000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogP6) / ((1 : Rat) - (q11EdgeS005G008082E2LogY ^ 2))))) + ((q11EdgeS005G008082E2LogK : Rat) * L2.lo))) = N3.frac (829367456198) 1099511627776 := root129_rdn_cert (829367456198 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1404513826889551770074744478072004617472654171977465044408158135254673309421607051478392840777930794996972746441666053381715074458420621013024768000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((829367456200 : Int)-1) * 1404513826889551770074744478072004617472654171977465044408158135254673309421607051478392840777930794996972746441666053381715074458420621013024768000000000000000000000 < (1059432233709977378685214125528362959974672111334954441786012957027175392716168841636181627778771219591667676749484556355065782393479063282849653482896098971121336899 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (1059432233709977378685214125528362959974672111334954441786012957027175392716168841636181627778771219591667676749484556355065782393479063282849653482896098971121336899 : Int) * 1099511627776 ≤ (829367456200 : Int) * 1404513826889551770074744478072004617472654171977465044408158135254673309421607051478392840777930794996972746441666053381715074458420621013024768000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogP6) / ((1 : Rat) - (q11EdgeS005G008082E2LogY ^ 2))))) + ((q11EdgeS005G008082E2LogUp - q11EdgeS005G008082E2LogDown) / q11EdgeS005G008082E2LogDown)) + ((q11EdgeS005G008082E2LogK : Rat) * L2.hi))) = N3.frac (829367456200) 1099511627776 := root129_rup_cert (829367456200 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G008082E2LogPositive.lo = N3.frac (414683728099) (549755813888) := by simp only [q11EdgeS005G008082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G008082E2LogPositive.hi = N3.frac (103670932025) (137438953472) := by simp only [q11EdgeS005G008082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (829367456198 : Int) * 549755813888 = (414683728099 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogP6) / ((1 : Rat) - (q11EdgeS005G008082E2LogY ^ 2))))) + ((q11EdgeS005G008082E2LogK : Rat) * L2.lo))) = q11EdgeS005G008082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (829367456200 : Int) * 137438953472 = (103670932025 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082E2LogY * q11EdgeS005G008082E2LogP6) / ((1 : Rat) - (q11EdgeS005G008082E2LogY ^ 2))))) + ((q11EdgeS005G008082E2LogUp - q11EdgeS005G008082E2LogDown) / q11EdgeS005G008082E2LogDown)) + ((q11EdgeS005G008082E2LogK : Rat) * L2.hi))) = q11EdgeS005G008082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G008082E2LogValue : QI := ⟨((414683728099 : Rat) / 549755813888), ((103670932025 : Rat) / 137438953472)⟩
theorem q11EdgeS005G008082E2LogValue_exact : logI q11EdgeS005G008082E2LogArgument = q11EdgeS005G008082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G008082E2LogArgument q11EdgeS005G008082E2LogK q11EdgeS005G008082E2LogPositive q11EdgeS005G008082E2LogValue q11EdgeS005G008082E2LogK_exact q11EdgeS005G008082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082E2LogArgument = N3.frac (13965381792858853718148156040485764326894481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (6568439143957869066222210014274762025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 6568439143957869066222210014274762025000000 < (13965381792858853718148156040485764326894481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G008082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082E2LogPositive.lo = N3.frac (414683728099) (549755813888) := by simp only [q11EdgeS005G008082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G008082E2LogPositive.hi = N3.frac (103670932025) (137438953472) := by simp only [q11EdgeS005G008082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G008082E2LogValue.lo = N3.frac (414683728099) (549755813888) := by simp only [q11EdgeS005G008082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G008082E2LogValue.hi = N3.frac (103670932025) (137438953472) := by simp only [q11EdgeS005G008082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (414683728099 : Int) * 549755813888 = (414683728099 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G008082E2LogPositive.lo = q11EdgeS005G008082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (103670932025 : Int) * 137438953472 = (103670932025 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G008082E2LogPositive.hi = q11EdgeS005G008082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G008082E2AtanMagnitude : Rat := ((2314990337136800649559 : Rat) / 2933632821575000000000)
def q11EdgeS005G008082E2AtanReduced : Rat := ((2314990337136800649559 : Rat) / 2933632821575000000000)
def q11EdgeS005G008082E2AtanRatio : Rat := ((459062883822202598236 : Rat) / 18679502297710401948677)
def q11EdgeS005G008082E2AtanDown : Rat := ((3377666135 : Rat) / 137438953472)
def q11EdgeS005G008082E2AtanUp : Rat := ((27021329081 : Rat) / 1099511627776)
def q11EdgeS005G008082E2AtanIndex : Nat := 3
theorem q11EdgeS005G008082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G008082E2AtanArgument = q11EdgeS005G008082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G008082E2AtanArgument = N3.frac (-2314990337136800649559) (2933632821575000000000) := by simp only [q11EdgeS005G008082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-2314990337136800649559 : Int) * 1 < (0 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G008082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G008082E2AtanArgument) = N3.frac (2314990337136800649559) (2933632821575000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-2314990337136800649559) (2933632821575000000000))
  have hBridge8 : q11EdgeS005G008082E2AtanMagnitude = N3.frac (2314990337136800649559) (2933632821575000000000) := by simp only [q11EdgeS005G008082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2314990337136800649559 : Int) * 2933632821575000000000 = (2314990337136800649559 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G008082E2AtanArgument) = q11EdgeS005G008082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G008082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G008082E2AtanMagnitude = q11EdgeS005G008082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G008082E2AtanMagnitude = N3.frac (2314990337136800649559) (2933632821575000000000) := by simp only [q11EdgeS005G008082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (2314990337136800649559 : Int) * 1 ≤ (1 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G008082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G008082E2AtanReduced = N3.frac (2314990337136800649559) (2933632821575000000000) := by simp only [q11EdgeS005G008082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2314990337136800649559 : Int) * 2933632821575000000000 = (2314990337136800649559 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G008082E2AtanMagnitude = q11EdgeS005G008082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G008082E2AtanIndex_exact : atIdx q11EdgeS005G008082E2AtanReduced = q11EdgeS005G008082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G008082E2AtanReduced = N3.frac (2314990337136800649559) (2933632821575000000000) := by simp only [q11EdgeS005G008082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 2933632821575000000000 ≤ (2314990337136800649559 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G008082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 2933632821575000000000 ≤ (2314990337136800649559 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G008082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 2933632821575000000000 ≤ (2314990337136800649559 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G008082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G008082E2AtanIndex]
theorem q11EdgeS005G008082E2AtanRatio_exact : (q11EdgeS005G008082E2AtanReduced - (q11EdgeS005G008082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G008082E2AtanReduced * ((q11EdgeS005G008082E2AtanIndex : Rat) / 4)) = q11EdgeS005G008082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G008082E2AtanReduced = N3.frac (2314990337136800649559) (2933632821575000000000) := by simp only [q11EdgeS005G008082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G008082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G008082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G008082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G008082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((2314990337136800649559 : Int) * 4 - (3 : Int) * 2933632821575000000000) * (2933632821575000000000 : Int) = (114765720955550649559 : Int) * 2933632821575000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G008082E2AtanReduced - ((q11EdgeS005G008082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (114765720955550649559) (2933632821575000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11734531286300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2314990337136800649559 : Int) * (3 : Int) * (11734531286300000000000 : Int) = (6944971011410401948677 : Int) * 2933632821575000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082E2AtanReduced * ((q11EdgeS005G008082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (6944971011410401948677) (11734531286300000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11734531286300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11734531286300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 11734531286300000000000 + (6944971011410401948677 : Int) * 1) * (11734531286300000000000 : Int) = (18679502297710401948677 : Int) * 1 * 11734531286300000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G008082E2AtanReduced * ((q11EdgeS005G008082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (18679502297710401948677) (11734531286300000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (11734531286300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18679502297710401948677 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (18679502297710401948677 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (114765720955550649559 : Int) * 11734531286300000000000 * (18679502297710401948677 : Int) = (459062883822202598236 : Int) * 2933632821575000000000 * (18679502297710401948677 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G008082E2AtanReduced - ((q11EdgeS005G008082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G008082E2AtanReduced * ((q11EdgeS005G008082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (459062883822202598236) (18679502297710401948677) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G008082E2AtanRatio = N3.frac (459062883822202598236) (18679502297710401948677) := by simp only [q11EdgeS005G008082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (18679502297710401948677 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (18679502297710401948677 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (459062883822202598236 : Int) * 18679502297710401948677 = (459062883822202598236 : Int) * 18679502297710401948677 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G008082E2AtanReduced - ((q11EdgeS005G008082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G008082E2AtanReduced * ((q11EdgeS005G008082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G008082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G008082E2AtanDown_exact : rdn q11EdgeS005G008082E2AtanRatio = q11EdgeS005G008082E2AtanDown := by
  have hBridge1 : q11EdgeS005G008082E2AtanRatio = N3.frac (459062883822202598236) (18679502297710401948677) := by simp only [q11EdgeS005G008082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (18679502297710401948677 : Nat) := by decide +kernel
  have hInt3 : (27021329080 : Int) * 18679502297710401948677 ≤ (459062883822202598236 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (459062883822202598236 : Int) * 1099511627776 < ((27021329080 : Int)+1) * 18679502297710401948677 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G008082E2AtanRatio) = N3.frac (27021329080) 1099511627776 := root129_rdn_cert (27021329080 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G008082E2AtanDown = N3.frac (3377666135) (137438953472) := by simp only [q11EdgeS005G008082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (27021329080 : Int) * 137438953472 = (3377666135 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G008082E2AtanRatio) = q11EdgeS005G008082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G008082E2AtanUp_exact : rup q11EdgeS005G008082E2AtanRatio = q11EdgeS005G008082E2AtanUp := by
  have hBridge1 : q11EdgeS005G008082E2AtanRatio = N3.frac (459062883822202598236) (18679502297710401948677) := by simp only [q11EdgeS005G008082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (18679502297710401948677 : Nat) := by decide +kernel
  have hInt3 : ((27021329081 : Int)-1) * 18679502297710401948677 < (459062883822202598236 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (459062883822202598236 : Int) * 1099511627776 ≤ (27021329081 : Int) * 18679502297710401948677 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G008082E2AtanRatio) = N3.frac (27021329081) 1099511627776 := root129_rup_cert (27021329081 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G008082E2AtanUp = N3.frac (27021329081) (1099511627776) := by simp only [q11EdgeS005G008082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (27021329081 : Int) * 1099511627776 = (27021329081 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G008082E2AtanRatio) = q11EdgeS005G008082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G008082E2AtanH0 : Rat := ((1666265567213107416122567453103765402279598321648754708801818080534265587331516630961153117928743326064768220051857 : Rat) / (693 * 2 ^ 370))
def q11EdgeS005G008082E2AtanH1 : Rat := ((29399053994909544019931758405816040104232423728126763389935224188800590524405348418043671551 : Rat) / (693 * 2 ^ 296))
def q11EdgeS005G008082E2AtanH2 : Rat := ((4668796692506210007744557249163583314974002594305226818730540540607797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS005G008082E2AtanH3 : Rat := ((35307794871070878113579404742567891840053951519 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G008082E2AtanH4 : Rat := ((207681447589588656858599 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G008082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G008082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G008082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G008082E2AtanP1 : Rat := ((11408628519525838225 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G008082E2AtanP2 : Rat := ((130156804696538319301507183388871150625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G008082E2AtanP3 : Rat := ((1484910634071281633312802385559626253374673164973357640625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G008082E2AtanP4 : Rat := ((16940793808812819492797005001243090725429855762956978251045650538411437890625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G008082E2AtanP5 : Rat := ((193271223390628682944840148694305332697013240611901483561341468498321884547870142554478994140625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G008082E2AtanP6 : Rat := ((2204959591177975666635218892563854948199078026718980181421190153398057632108707724304931527030512471563066650390625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G008082E2AtanH6_exact : hsum (-q11EdgeS005G008082E2AtanDown ^ 2) 6 0 = q11EdgeS005G008082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G008082E2AtanDown = N3.frac (3377666135) (137438953472) := by simp only [q11EdgeS005G008082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3377666135 : Int) * (3377666135 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11408628519525838225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanDown) = N3.frac (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082E2AtanDown ^ 2) = (q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanDown) := pow_two q11EdgeS005G008082E2AtanDown
  have hBridge8 : (q11EdgeS005G008082E2AtanDown ^ 2) = N3.frac (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082E2AtanDown ^ 2)) = N3.frac (-11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G008082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G008082E2AtanH5_exact : hsum (-q11EdgeS005G008082E2AtanDown ^ 2) 5 1 = q11EdgeS005G008082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G008082E2AtanDown = N3.frac (3377666135) (137438953472) := by simp only [q11EdgeS005G008082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3377666135 : Int) * (3377666135 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11408628519525838225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanDown) = N3.frac (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082E2AtanDown ^ 2) = (q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanDown) := pow_two q11EdgeS005G008082E2AtanDown
  have hBridge8 : (q11EdgeS005G008082E2AtanDown ^ 2) = N3.frac (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082E2AtanDown ^ 2)) = N3.frac (-11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-11408628519525838225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G008082E2AtanDown ^ 2)) * q11EdgeS005G008082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G008082E2AtanDown ^ 2)) * q11EdgeS005G008082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G008082E2AtanDown ^ 2)) * q11EdgeS005G008082E2AtanH6)) = q11EdgeS005G008082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082E2AtanDown ^ 2) 5 0 q11EdgeS005G008082E2AtanH6 q11EdgeS005G008082E2AtanH5 q11EdgeS005G008082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8dac95326daa3c30 : q11EdgeS005G008082E2AtanH4 = N3.frac (207681447589588656858599) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G008082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082E2AtanH4_exact : hsum (-q11EdgeS005G008082E2AtanDown ^ 2) 4 2 = q11EdgeS005G008082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G008082E2AtanDown = N3.frac (3377666135) (137438953472) := by simp only [q11EdgeS005G008082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3377666135 : Int) * (3377666135 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11408628519525838225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanDown) = N3.frac (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082E2AtanDown ^ 2) = (q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanDown) := pow_two q11EdgeS005G008082E2AtanDown
  have hBridge8 : (q11EdgeS005G008082E2AtanDown ^ 2) = N3.frac (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082E2AtanDown ^ 2)) = N3.frac (-11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082E2AtanH4 = N3.frac (207681447589588656858599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_8dac95326daa3c30
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11408628519525838225 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-11408628519525838225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G008082E2AtanDown ^ 2)) * q11EdgeS005G008082E2AtanH5) = N3.frac (-11408628519525838225) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-11408628519525838225 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207681447589588656858599 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G008082E2AtanDown ^ 2)) * q11EdgeS005G008082E2AtanH5)) = N3.frac (207681447589588656858599) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207681447589588656858599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207681447589588656858599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G008082E2AtanDown ^ 2)) * q11EdgeS005G008082E2AtanH5)) = q11EdgeS005G008082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082E2AtanDown ^ 2) 4 1 q11EdgeS005G008082E2AtanH5 q11EdgeS005G008082E2AtanH4 q11EdgeS005G008082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a43711c1ed5e7011 : q11EdgeS005G008082E2AtanH3 = N3.frac (35307794871070878113579404742567891840053951519) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G008082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082E2AtanH3_exact : hsum (-q11EdgeS005G008082E2AtanDown ^ 2) 3 3 = q11EdgeS005G008082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G008082E2AtanDown = N3.frac (3377666135) (137438953472) := by simp only [q11EdgeS005G008082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3377666135 : Int) * (3377666135 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11408628519525838225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanDown) = N3.frac (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082E2AtanDown ^ 2) = (q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanDown) := pow_two q11EdgeS005G008082E2AtanDown
  have hBridge8 : (q11EdgeS005G008082E2AtanDown ^ 2) = N3.frac (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082E2AtanDown ^ 2)) = N3.frac (-11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082E2AtanH3 = N3.frac (35307794871070878113579404742567891840053951519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a43711c1ed5e7011
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082E2AtanH4 = N3.frac (207681447589588656858599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_8dac95326daa3c30
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11408628519525838225 : Int) * (207681447589588656858599 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-2369360485946991801881857329587540774146775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082E2AtanDown ^ 2)) * q11EdgeS005G008082E2AtanH4) = N3.frac (-2369360485946991801881857329587540774146775) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-2369360485946991801881857329587540774146775 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35307794871070878113579404742567891840053951519 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G008082E2AtanDown ^ 2)) * q11EdgeS005G008082E2AtanH4)) = N3.frac (35307794871070878113579404742567891840053951519) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35307794871070878113579404742567891840053951519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35307794871070878113579404742567891840053951519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G008082E2AtanDown ^ 2)) * q11EdgeS005G008082E2AtanH4)) = q11EdgeS005G008082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082E2AtanDown ^ 2) 3 2 q11EdgeS005G008082E2AtanH4 q11EdgeS005G008082E2AtanH3 q11EdgeS005G008082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_26b5b4e0c8820e2b : q11EdgeS005G008082E2AtanH2 = N3.frac (4668796692506210007744557249163583314974002594305226818730540540607797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G008082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082E2AtanH2_exact : hsum (-q11EdgeS005G008082E2AtanDown ^ 2) 2 4 = q11EdgeS005G008082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G008082E2AtanDown = N3.frac (3377666135) (137438953472) := by simp only [q11EdgeS005G008082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3377666135 : Int) * (3377666135 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11408628519525838225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanDown) = N3.frac (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082E2AtanDown ^ 2) = (q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanDown) := pow_two q11EdgeS005G008082E2AtanDown
  have hBridge8 : (q11EdgeS005G008082E2AtanDown ^ 2) = N3.frac (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082E2AtanDown ^ 2)) = N3.frac (-11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082E2AtanH2 = N3.frac (4668796692506210007744557249163583314974002594305226818730540540607797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_26b5b4e0c8820e2b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082E2AtanH3 = N3.frac (35307794871070878113579404742567891840053951519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a43711c1ed5e7011
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11408628519525838225 : Int) * (35307794871070878113579404742567891840053951519 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-402813515527667336300622932513539846726535379985472724131987013775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082E2AtanDown ^ 2)) * q11EdgeS005G008082E2AtanH3) = N3.frac (-402813515527667336300622932513539846726535379985472724131987013775) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-402813515527667336300622932513539846726535379985472724131987013775 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4668796692506210007744557249163583314974002594305226818730540540607797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G008082E2AtanDown ^ 2)) * q11EdgeS005G008082E2AtanH3)) = N3.frac (4668796692506210007744557249163583314974002594305226818730540540607797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4668796692506210007744557249163583314974002594305226818730540540607797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4668796692506210007744557249163583314974002594305226818730540540607797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G008082E2AtanDown ^ 2)) * q11EdgeS005G008082E2AtanH3)) = q11EdgeS005G008082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082E2AtanDown ^ 2) 2 3 q11EdgeS005G008082E2AtanH3 q11EdgeS005G008082E2AtanH2 q11EdgeS005G008082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_07114b6b25ddc157 : q11EdgeS005G008082E2AtanH1 = N3.frac (29399053994909544019931758405816040104232423728126763389935224188800590524405348418043671551) (((693 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G008082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082E2AtanH1_exact : hsum (-q11EdgeS005G008082E2AtanDown ^ 2) 1 5 = q11EdgeS005G008082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G008082E2AtanDown = N3.frac (3377666135) (137438953472) := by simp only [q11EdgeS005G008082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3377666135 : Int) * (3377666135 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11408628519525838225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanDown) = N3.frac (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082E2AtanDown ^ 2) = (q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanDown) := pow_two q11EdgeS005G008082E2AtanDown
  have hBridge8 : (q11EdgeS005G008082E2AtanDown ^ 2) = N3.frac (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082E2AtanDown ^ 2)) = N3.frac (-11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082E2AtanH1 = N3.frac (29399053994909544019931758405816040104232423728126763389935224188800590524405348418043671551) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_07114b6b25ddc157
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082E2AtanH2 = N3.frac (4668796692506210007744557249163583314974002594305226818730540540607797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_26b5b4e0c8820e2b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11408628519525838225 : Int) * (4668796692506210007744557249163583314974002594305226818730540540607797 : Int) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (-10652913419598850568926220594357095948151205425191228624053548753289490927825277479128065 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082E2AtanDown ^ 2)) * q11EdgeS005G008082E2AtanH2) = N3.frac (-10652913419598850568926220594357095948151205425191228624053548753289490927825277479128065) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 296 : Nat) : Int) + (-10652913419598850568926220594357095948151205425191228624053548753289490927825277479128065 : Int) * 3) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (29399053994909544019931758405816040104232423728126763389935224188800590524405348418043671551 : Int) * 3 * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G008082E2AtanDown ^ 2)) * q11EdgeS005G008082E2AtanH2)) = N3.frac (29399053994909544019931758405816040104232423728126763389935224188800590524405348418043671551) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (29399053994909544019931758405816040104232423728126763389935224188800590524405348418043671551 : Int) * ((693 * 2 ^ 296 : Nat) : Int) = (29399053994909544019931758405816040104232423728126763389935224188800590524405348418043671551 : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G008082E2AtanDown ^ 2)) * q11EdgeS005G008082E2AtanH2)) = q11EdgeS005G008082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082E2AtanDown ^ 2) 1 4 q11EdgeS005G008082E2AtanH2 q11EdgeS005G008082E2AtanH1 q11EdgeS005G008082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a6d329c5b6f9d1b5 : q11EdgeS005G008082E2AtanH0 = N3.frac (1666265567213107416122567453103765402279598321648754708801818080534265587331516630961153117928743326064768220051857) (((693 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G008082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082E2AtanH0_exact : hsum (-q11EdgeS005G008082E2AtanDown ^ 2) 0 6 = q11EdgeS005G008082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G008082E2AtanDown = N3.frac (3377666135) (137438953472) := by simp only [q11EdgeS005G008082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3377666135 : Int) * (3377666135 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11408628519525838225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanDown) = N3.frac (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082E2AtanDown ^ 2) = (q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanDown) := pow_two q11EdgeS005G008082E2AtanDown
  have hBridge8 : (q11EdgeS005G008082E2AtanDown ^ 2) = N3.frac (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082E2AtanDown ^ 2)) = N3.frac (-11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082E2AtanH0 = N3.frac (1666265567213107416122567453103765402279598321648754708801818080534265587331516630961153117928743326064768220051857) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a6d329c5b6f9d1b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082E2AtanH1 = N3.frac (29399053994909544019931758405816040104232423728126763389935224188800590524405348418043671551) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_07114b6b25ddc157
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11408628519525838225 : Int) * (29399053994909544019931758405816040104232423728126763389935224188800590524405348418043671551 : Int) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (-335402885853405051100441757045411131062036898154137687938226176078967578613187990878529693036858205189860836975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082E2AtanDown ^ 2)) * q11EdgeS005G008082E2AtanH1) = N3.frac (-335402885853405051100441757045411131062036898154137687938226176078967578613187990878529693036858205189860836975) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 370 : Nat) : Int) + (-335402885853405051100441757045411131062036898154137687938226176078967578613187990878529693036858205189860836975 : Int) * 1) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (1666265567213107416122567453103765402279598321648754708801818080534265587331516630961153117928743326064768220051857 : Int) * 1 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G008082E2AtanDown ^ 2)) * q11EdgeS005G008082E2AtanH1)) = N3.frac (1666265567213107416122567453103765402279598321648754708801818080534265587331516630961153117928743326064768220051857) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1666265567213107416122567453103765402279598321648754708801818080534265587331516630961153117928743326064768220051857 : Int) * ((693 * 2 ^ 370 : Nat) : Int) = (1666265567213107416122567453103765402279598321648754708801818080534265587331516630961153117928743326064768220051857 : Int) * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G008082E2AtanDown ^ 2)) * q11EdgeS005G008082E2AtanH1)) = q11EdgeS005G008082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082E2AtanDown ^ 2) 0 5 q11EdgeS005G008082E2AtanH1 q11EdgeS005G008082E2AtanH0 q11EdgeS005G008082E2AtanH1_exact hBridge33
theorem q11EdgeS005G008082E2AtanP0_exact : (q11EdgeS005G008082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G008082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G008082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G008082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4c8951928a7c9ab4 : q11EdgeS005G008082E2AtanP1 = N3.frac (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G008082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082E2AtanP1_exact : (q11EdgeS005G008082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G008082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G008082E2AtanP1 = N3.frac (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4c8951928a7c9ab4
  have hBridge2 : q11EdgeS005G008082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082E2AtanDown = N3.frac (3377666135) (137438953472) := by simp only [q11EdgeS005G008082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3377666135 : Int) * (3377666135 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11408628519525838225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanDown) = N3.frac (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082E2AtanDown ^ 2) = (q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanDown) := pow_two q11EdgeS005G008082E2AtanDown
  have hBridge10 : (q11EdgeS005G008082E2AtanDown ^ 2) = N3.frac (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11408628519525838225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11408628519525838225 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082E2AtanP0 * (q11EdgeS005G008082E2AtanDown ^ 2)) = N3.frac (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11408628519525838225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (11408628519525838225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082E2AtanP0 * (q11EdgeS005G008082E2AtanDown ^ 2)) = q11EdgeS005G008082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082E2AtanDown ^ 2) 0 q11EdgeS005G008082E2AtanP0 q11EdgeS005G008082E2AtanP1 q11EdgeS005G008082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_95c3228c3b453cd8 : q11EdgeS005G008082E2AtanP2 = N3.frac (130156804696538319301507183388871150625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G008082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082E2AtanP2_exact : (q11EdgeS005G008082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G008082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G008082E2AtanP2 = N3.frac (130156804696538319301507183388871150625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_95c3228c3b453cd8
  have hBridge2 : q11EdgeS005G008082E2AtanP1 = N3.frac (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4c8951928a7c9ab4
  have hBridge3 : q11EdgeS005G008082E2AtanDown = N3.frac (3377666135) (137438953472) := by simp only [q11EdgeS005G008082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3377666135 : Int) * (3377666135 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11408628519525838225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanDown) = N3.frac (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082E2AtanDown ^ 2) = (q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanDown) := pow_two q11EdgeS005G008082E2AtanDown
  have hBridge10 : (q11EdgeS005G008082E2AtanDown ^ 2) = N3.frac (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11408628519525838225 : Int) * (11408628519525838225 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (130156804696538319301507183388871150625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082E2AtanP1 * (q11EdgeS005G008082E2AtanDown ^ 2)) = N3.frac (130156804696538319301507183388871150625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (130156804696538319301507183388871150625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (130156804696538319301507183388871150625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082E2AtanP1 * (q11EdgeS005G008082E2AtanDown ^ 2)) = q11EdgeS005G008082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082E2AtanDown ^ 2) 1 q11EdgeS005G008082E2AtanP1 q11EdgeS005G008082E2AtanP2 q11EdgeS005G008082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_787e11ad68f6a75e : q11EdgeS005G008082E2AtanP3 = N3.frac (1484910634071281633312802385559626253374673164973357640625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G008082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082E2AtanP3_exact : (q11EdgeS005G008082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G008082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G008082E2AtanP3 = N3.frac (1484910634071281633312802385559626253374673164973357640625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_787e11ad68f6a75e
  have hBridge2 : q11EdgeS005G008082E2AtanP2 = N3.frac (130156804696538319301507183388871150625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_95c3228c3b453cd8
  have hBridge3 : q11EdgeS005G008082E2AtanDown = N3.frac (3377666135) (137438953472) := by simp only [q11EdgeS005G008082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3377666135 : Int) * (3377666135 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11408628519525838225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanDown) = N3.frac (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082E2AtanDown ^ 2) = (q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanDown) := pow_two q11EdgeS005G008082E2AtanDown
  have hBridge10 : (q11EdgeS005G008082E2AtanDown ^ 2) = N3.frac (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (130156804696538319301507183388871150625 : Int) * (11408628519525838225 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (1484910634071281633312802385559626253374673164973357640625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082E2AtanP2 * (q11EdgeS005G008082E2AtanDown ^ 2)) = N3.frac (1484910634071281633312802385559626253374673164973357640625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1484910634071281633312802385559626253374673164973357640625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (1484910634071281633312802385559626253374673164973357640625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082E2AtanP2 * (q11EdgeS005G008082E2AtanDown ^ 2)) = q11EdgeS005G008082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082E2AtanDown ^ 2) 2 q11EdgeS005G008082E2AtanP2 q11EdgeS005G008082E2AtanP3 q11EdgeS005G008082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_09166977e00c694f : q11EdgeS005G008082E2AtanP4 = N3.frac (16940793808812819492797005001243090725429855762956978251045650538411437890625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G008082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082E2AtanP4_exact : (q11EdgeS005G008082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G008082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G008082E2AtanP4 = N3.frac (16940793808812819492797005001243090725429855762956978251045650538411437890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_09166977e00c694f
  have hBridge2 : q11EdgeS005G008082E2AtanP3 = N3.frac (1484910634071281633312802385559626253374673164973357640625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_787e11ad68f6a75e
  have hBridge3 : q11EdgeS005G008082E2AtanDown = N3.frac (3377666135) (137438953472) := by simp only [q11EdgeS005G008082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3377666135 : Int) * (3377666135 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11408628519525838225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanDown) = N3.frac (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082E2AtanDown ^ 2) = (q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanDown) := pow_two q11EdgeS005G008082E2AtanDown
  have hBridge10 : (q11EdgeS005G008082E2AtanDown ^ 2) = N3.frac (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1484910634071281633312802385559626253374673164973357640625 : Int) * (11408628519525838225 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (16940793808812819492797005001243090725429855762956978251045650538411437890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082E2AtanP3 * (q11EdgeS005G008082E2AtanDown ^ 2)) = N3.frac (16940793808812819492797005001243090725429855762956978251045650538411437890625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16940793808812819492797005001243090725429855762956978251045650538411437890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (16940793808812819492797005001243090725429855762956978251045650538411437890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082E2AtanP3 * (q11EdgeS005G008082E2AtanDown ^ 2)) = q11EdgeS005G008082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082E2AtanDown ^ 2) 3 q11EdgeS005G008082E2AtanP3 q11EdgeS005G008082E2AtanP4 q11EdgeS005G008082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ab4ceb7b7b42cc1d : q11EdgeS005G008082E2AtanP5 = N3.frac (193271223390628682944840148694305332697013240611901483561341468498321884547870142554478994140625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G008082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082E2AtanP5_exact : (q11EdgeS005G008082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G008082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G008082E2AtanP5 = N3.frac (193271223390628682944840148694305332697013240611901483561341468498321884547870142554478994140625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ab4ceb7b7b42cc1d
  have hBridge2 : q11EdgeS005G008082E2AtanP4 = N3.frac (16940793808812819492797005001243090725429855762956978251045650538411437890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_09166977e00c694f
  have hBridge3 : q11EdgeS005G008082E2AtanDown = N3.frac (3377666135) (137438953472) := by simp only [q11EdgeS005G008082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3377666135 : Int) * (3377666135 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11408628519525838225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanDown) = N3.frac (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082E2AtanDown ^ 2) = (q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanDown) := pow_two q11EdgeS005G008082E2AtanDown
  have hBridge10 : (q11EdgeS005G008082E2AtanDown ^ 2) = N3.frac (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16940793808812819492797005001243090725429855762956978251045650538411437890625 : Int) * (11408628519525838225 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (193271223390628682944840148694305332697013240611901483561341468498321884547870142554478994140625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082E2AtanP4 * (q11EdgeS005G008082E2AtanDown ^ 2)) = N3.frac (193271223390628682944840148694305332697013240611901483561341468498321884547870142554478994140625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (193271223390628682944840148694305332697013240611901483561341468498321884547870142554478994140625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (193271223390628682944840148694305332697013240611901483561341468498321884547870142554478994140625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082E2AtanP4 * (q11EdgeS005G008082E2AtanDown ^ 2)) = q11EdgeS005G008082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082E2AtanDown ^ 2) 4 q11EdgeS005G008082E2AtanP4 q11EdgeS005G008082E2AtanP5 q11EdgeS005G008082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6e9a29820261e49c : q11EdgeS005G008082E2AtanP6 = N3.frac (2204959591177975666635218892563854948199078026718980181421190153398057632108707724304931527030512471563066650390625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G008082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082E2AtanP6_exact : (q11EdgeS005G008082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G008082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G008082E2AtanP6 = N3.frac (2204959591177975666635218892563854948199078026718980181421190153398057632108707724304931527030512471563066650390625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_6e9a29820261e49c
  have hBridge2 : q11EdgeS005G008082E2AtanP5 = N3.frac (193271223390628682944840148694305332697013240611901483561341468498321884547870142554478994140625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ab4ceb7b7b42cc1d
  have hBridge3 : q11EdgeS005G008082E2AtanDown = N3.frac (3377666135) (137438953472) := by simp only [q11EdgeS005G008082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3377666135 : Int) * (3377666135 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (11408628519525838225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanDown) = N3.frac (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082E2AtanDown ^ 2) = (q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanDown) := pow_two q11EdgeS005G008082E2AtanDown
  have hBridge10 : (q11EdgeS005G008082E2AtanDown ^ 2) = N3.frac (11408628519525838225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (193271223390628682944840148694305332697013240611901483561341468498321884547870142554478994140625 : Int) * (11408628519525838225 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (2204959591177975666635218892563854948199078026718980181421190153398057632108707724304931527030512471563066650390625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082E2AtanP5 * (q11EdgeS005G008082E2AtanDown ^ 2)) = N3.frac (2204959591177975666635218892563854948199078026718980181421190153398057632108707724304931527030512471563066650390625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2204959591177975666635218892563854948199078026718980181421190153398057632108707724304931527030512471563066650390625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (2204959591177975666635218892563854948199078026718980181421190153398057632108707724304931527030512471563066650390625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082E2AtanP5 * (q11EdgeS005G008082E2AtanDown ^ 2)) = q11EdgeS005G008082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082E2AtanDown ^ 2) 5 q11EdgeS005G008082E2AtanP5 q11EdgeS005G008082E2AtanP6 q11EdgeS005G008082E2AtanP5_exact hBridge19
def q11EdgeS005G008082E2AtanSeries : QI := ⟨((1382050686079555917684198058313014225900585193370806410819169318505390309996811508635253408259467879325092914818870616060506790364049347174556105565 : Rat) / (9009 * 2 ^ 481)), ((1382050686130712871344357350297724401802480927468259598151117404923498987691774296352076084206934653203188516537495113510182518538733356340647429283 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS005G008082E2AtanShifted : QI := ⟨((17918341505471057606286762169839864940811687240308664441376168579031151316752472383984046672022692968288434916475385890099701302167680575928187485867495927932667393 : Rat) / (4295825958251953125 * 2 ^ 481)), ((17918341505495451142719222457584531862392445026574927667803688533594600283680545827308780703670146901442266053695588572492791307002632698472200273373499029436348927 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G008082E2AtanPositive : QI := ⟨((17918341505471057606286762169839864940811687240308664441376168579031151316752472383984046672022692968288434916475385890099701302167680575928187485867495927932667393 : Rat) / (4295825958251953125 * 2 ^ 481)), ((17918341505495451142719222457584531862392445026574927667803688533594600283680545827308780703670146901442266053695588572492791307002632698472200273373499029436348927 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G008082E2AtanValue : QI := ⟨((-734552842653 : Rat) / 1099511627776), ((-734552842651 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_07bdfab21f2d76d1 : q11EdgeS005G008082E2AtanSeries.lo = N3.frac (1382050686079555917684198058313014225900585193370806410819169318505390309996811508635253408259467879325092914818870616060506790364049347174556105565) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G008082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_741c5340ce364c0f : q11EdgeS005G008082E2AtanSeries.hi = N3.frac (1382050686130712871344357350297724401802480927468259598151117404923498987691774296352076084206934653203188516537495113510182518538733356340647429283) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G008082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082E2AtanSeries_exact : atser q11EdgeS005G008082E2AtanRatio = q11EdgeS005G008082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G008082E2AtanRatio q11EdgeS005G008082E2AtanDown q11EdgeS005G008082E2AtanUp q11EdgeS005G008082E2AtanH0 q11EdgeS005G008082E2AtanP6 q11EdgeS005G008082E2AtanSeries
    q11EdgeS005G008082E2AtanDown_exact q11EdgeS005G008082E2AtanUp_exact q11EdgeS005G008082E2AtanH0_exact q11EdgeS005G008082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082E2AtanDown = N3.frac (3377666135) (137438953472) := by simp only [q11EdgeS005G008082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G008082E2AtanUp = N3.frac (27021329081) (1099511627776) := by simp only [q11EdgeS005G008082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G008082E2AtanH0 = N3.frac (1666265567213107416122567453103765402279598321648754708801818080534265587331516630961153117928743326064768220051857) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a6d329c5b6f9d1b5
  have hBridge7 : q11EdgeS005G008082E2AtanP6 = N3.frac (2204959591177975666635218892563854948199078026718980181421190153398057632108707724304931527030512471563066650390625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_6e9a29820261e49c
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 137438953472 ≤ (3377666135 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G008082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (3377666135 : Int) * (1666265567213107416122567453103765402279598321648754708801818080534265587331516630961153117928743326064768220051857 : Int) * (((693 * 2 ^ 407 : Nat) : Int) : Int) = (5628088778292279247554549095601789040264451052435836144841687357051291581425548742586779386977577675556230433493385332762695 : Int) * 137438953472 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanH0) = N3.frac (5628088778292279247554549095601789040264451052435836144841687357051291581425548742586779386977577675556230433493385332762695) (((693 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3377666135 : Int) * (2204959591177975666635218892563854948199078026718980181421190153398057632108707724304931527030512471563066650390625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (7447617340165293167047828251725136183584205089071324520522510152528074438751870718997683632344799086893720741772298583984375 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanP6) = N3.frac (7447617340165293167047828251725136183584205089071324520522510152528074438751870718997683632344799086893720741772298583984375) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7447617340165293167047828251725136183584205089071324520522510152528074438751870718997683632344799086893720741772298583984375 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (7447617340165293167047828251725136183584205089071324520522510152528074438751870718997683632344799086893720741772298583984375 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanP6) / (13 : Rat)) = N3.frac (7447617340165293167047828251725136183584205089071324520522510152528074438751870718997683632344799086893720741772298583984375) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((5628088778292279247554549095601789040264451052435836144841687357051291581425548742586779386977577675556230433493385332762695 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (7447617340165293167047828251725136183584205089071324520522510152528074438751870718997683632344799086893720741772298583984375 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1382050686079555917684198058313014225900585193370806410819169318505390309996811508635253408259467879325092914818870616060506790364049347174556105565 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanH0) - ((q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanP6) / (13 : Rat))) = N3.frac (1382050686079555917684198058313014225900585193370806410819169318505390309996811508635253408259467879325092914818870616060506790364049347174556105565) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((5628088778292279247554549095601789040264451052435836144841687357051291581425548742586779386977577675556230433493385332762695 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (7447617340165293167047828251725136183584205089071324520522510152528074438751870718997683632344799086893720741772298583984375 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1382050686079555917694520455946483322230113483327697449569617026758843165782255707706657319431577972141623704333300507594941487312145753011958449315 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanH0) + ((q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanP6) / (13 : Rat))) = N3.frac (1382050686079555917694520455946483322230113483327697449569617026758843165782255707706657319431577972141623704333300507594941487312145753011958449315) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((27021329081 : Int) * 137438953472 - (3377666135 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge43 : (q11EdgeS005G008082E2AtanUp - q11EdgeS005G008082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1382050686079555917694520455946483322230113483327697449569617026758843165782255707706657319431577972141623704333300507594941487312145753011958449315 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 481 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1382050686130712871344357350297724401802480927468259598151117404923498987691774296352076084206934653203188516537495113510182518538733356340647429283 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanH0) + ((q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G008082E2AtanUp - q11EdgeS005G008082E2AtanDown)) = N3.frac (1382050686130712871344357350297724401802480927468259598151117404923498987691774296352076084206934653203188516537495113510182518538733356340647429283) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G008082E2AtanSeries.lo = N3.frac (1382050686079555917684198058313014225900585193370806410819169318505390309996811508635253408259467879325092914818870616060506790364049347174556105565) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_07bdfab21f2d76d1
  have hBridge52 : q11EdgeS005G008082E2AtanSeries.hi = N3.frac (1382050686130712871344357350297724401802480927468259598151117404923498987691774296352076084206934653203188516537495113510182518538733356340647429283) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_741c5340ce364c0f
  have hInt53 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1382050686079555917684198058313014225900585193370806410819169318505390309996811508635253408259467879325092914818870616060506790364049347174556105565 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (1382050686079555917684198058313014225900585193370806410819169318505390309996811508635253408259467879325092914818870616060506790364049347174556105565 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanH0) - ((q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanP6) / (13 : Rat))) = q11EdgeS005G008082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1382050686130712871344357350297724401802480927468259598151117404923498987691774296352076084206934653203188516537495113510182518538733356340647429283 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (1382050686130712871344357350297724401802480927468259598151117404923498987691774296352076084206934653203188516537495113510182518538733356340647429283 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanH0) + ((q11EdgeS005G008082E2AtanDown * q11EdgeS005G008082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G008082E2AtanUp - q11EdgeS005G008082E2AtanDown)) = q11EdgeS005G008082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_47978bea8e6b39f9 : q11EdgeS005G008082E2AtanShifted.lo = N3.frac (17918341505471057606286762169839864940811687240308664441376168579031151316752472383984046672022692968288434916475385890099701302167680575928187485867495927932667393) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G008082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1694a8e9b077f041 : q11EdgeS005G008082E2AtanShifted.hi = N3.frac (17918341505495451142719222457584531862392445026574927667803688533594600283680545827308780703670146901442266053695588572492791307002632698472200273373499029436348927) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G008082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082E2AtanShifted_exact : atanS q11EdgeS005G008082E2AtanReduced = q11EdgeS005G008082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G008082E2AtanReduced q11EdgeS005G008082E2AtanRatio q11EdgeS005G008082E2AtanIndex q11EdgeS005G008082E2AtanSeries q11EdgeS005G008082E2AtanShifted
    q11EdgeS005G008082E2AtanIndex_exact q11EdgeS005G008082E2AtanRatio_exact q11EdgeS005G008082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G008082E2AtanSeries.lo = N3.frac (1382050686079555917684198058313014225900585193370806410819169318505390309996811508635253408259467879325092914818870616060506790364049347174556105565) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_07bdfab21f2d76d1
  have hBridge9 : q11EdgeS005G008082E2AtanSeries.hi = N3.frac (1382050686130712871344357350297724401802480927468259598151117404923498987691774296352076084206934653203188516537495113510182518538733356340647429283) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_741c5340ce364c0f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (1382050686079555917684198058313014225900585193370806410819169318505390309996811508635253408259467879325092914818870616060506790364049347174556105565 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (17918341505471057606286762169839864940811687240308664441376168579031151316752472383984046672022692968288434916475385890099701302167680575928187485867495927932667393 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G008082E2AtanSeries.lo) = N3.frac (17918341505471057606286762169839864940811687240308664441376168579031151316752472383984046672022692968288434916475385890099701302167680575928187485867495927932667393) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (1382050686130712871344357350297724401802480927468259598151117404923498987691774296352076084206934653203188516537495113510182518538733356340647429283 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (17918341505495451142719222457584531862392445026574927667803688533594600283680545827308780703670146901442266053695588572492791307002632698472200273373499029436348927 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G008082E2AtanSeries.hi) = N3.frac (17918341505495451142719222457584531862392445026574927667803688533594600283680545827308780703670146901442266053695588572492791307002632698472200273373499029436348927) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G008082E2AtanShifted.lo = N3.frac (17918341505471057606286762169839864940811687240308664441376168579031151316752472383984046672022692968288434916475385890099701302167680575928187485867495927932667393) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_47978bea8e6b39f9
  have hBridge21 : q11EdgeS005G008082E2AtanShifted.hi = N3.frac (17918341505495451142719222457584531862392445026574927667803688533594600283680545827308780703670146901442266053695588572492791307002632698472200273373499029436348927) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1694a8e9b077f041
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (17918341505471057606286762169839864940811687240308664441376168579031151316752472383984046672022692968288434916475385890099701302167680575928187485867495927932667393 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (17918341505471057606286762169839864940811687240308664441376168579031151316752472383984046672022692968288434916475385890099701302167680575928187485867495927932667393 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G008082E2AtanSeries.lo) = q11EdgeS005G008082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (17918341505495451142719222457584531862392445026574927667803688533594600283680545827308780703670146901442266053695588572492791307002632698472200273373499029436348927 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (17918341505495451142719222457584531862392445026574927667803688533594600283680545827308780703670146901442266053695588572492791307002632698472200273373499029436348927 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G008082E2AtanSeries.hi) = q11EdgeS005G008082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G008082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d70cece77cb58301 : q11EdgeS005G008082E2AtanPositive.lo = N3.frac (17918341505471057606286762169839864940811687240308664441376168579031151316752472383984046672022692968288434916475385890099701302167680575928187485867495927932667393) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G008082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9aad304483b86c34 : q11EdgeS005G008082E2AtanPositive.hi = N3.frac (17918341505495451142719222457584531862392445026574927667803688533594600283680545827308780703670146901442266053695588572492791307002632698472200273373499029436348927) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G008082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082E2AtanPositive_exact : atanP q11EdgeS005G008082E2AtanMagnitude = q11EdgeS005G008082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G008082E2AtanMagnitude q11EdgeS005G008082E2AtanReduced q11EdgeS005G008082E2AtanShifted q11EdgeS005G008082E2AtanPositive
    q11EdgeS005G008082E2AtanReduced_exact q11EdgeS005G008082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082E2AtanMagnitude = N3.frac (2314990337136800649559) (2933632821575000000000) := by simp only [q11EdgeS005G008082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (2314990337136800649559 : Int) * 1 ≤ (1 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G008082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082E2AtanShifted.lo = N3.frac (17918341505471057606286762169839864940811687240308664441376168579031151316752472383984046672022692968288434916475385890099701302167680575928187485867495927932667393) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_47978bea8e6b39f9
  have hBridge10 : q11EdgeS005G008082E2AtanShifted.hi = N3.frac (17918341505495451142719222457584531862392445026574927667803688533594600283680545827308780703670146901442266053695588572492791307002632698472200273373499029436348927) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1694a8e9b077f041
  have hBridge11 : q11EdgeS005G008082E2AtanPositive.lo = N3.frac (17918341505471057606286762169839864940811687240308664441376168579031151316752472383984046672022692968288434916475385890099701302167680575928187485867495927932667393) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d70cece77cb58301
  have hBridge12 : q11EdgeS005G008082E2AtanPositive.hi = N3.frac (17918341505495451142719222457584531862392445026574927667803688533594600283680545827308780703670146901442266053695588572492791307002632698472200273373499029436348927) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9aad304483b86c34
  have hInt13 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (17918341505471057606286762169839864940811687240308664441376168579031151316752472383984046672022692968288434916475385890099701302167680575928187485867495927932667393 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (17918341505471057606286762169839864940811687240308664441376168579031151316752472383984046672022692968288434916475385890099701302167680575928187485867495927932667393 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G008082E2AtanShifted.lo = q11EdgeS005G008082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (17918341505495451142719222457584531862392445026574927667803688533594600283680545827308780703670146901442266053695588572492791307002632698472200273373499029436348927 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (17918341505495451142719222457584531862392445026574927667803688533594600283680545827308780703670146901442266053695588572492791307002632698472200273373499029436348927 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G008082E2AtanShifted.hi = q11EdgeS005G008082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G008082E2AtanValue_exact : atanI q11EdgeS005G008082E2AtanArgument = q11EdgeS005G008082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G008082E2AtanArgument q11EdgeS005G008082E2AtanMagnitude q11EdgeS005G008082E2AtanPositive q11EdgeS005G008082E2AtanValue
    q11EdgeS005G008082E2AtanMagnitude_exact q11EdgeS005G008082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082E2AtanArgument = N3.frac (-2314990337136800649559) (2933632821575000000000) := by simp only [q11EdgeS005G008082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-2314990337136800649559 : Int) * 1 < (0 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G008082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082E2AtanPositive.lo = N3.frac (17918341505471057606286762169839864940811687240308664441376168579031151316752472383984046672022692968288434916475385890099701302167680575928187485867495927932667393) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d70cece77cb58301
  have hBridge10 : q11EdgeS005G008082E2AtanPositive.hi = N3.frac (17918341505495451142719222457584531862392445026574927667803688533594600283680545827308780703670146901442266053695588572492791307002632698472200273373499029436348927) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9aad304483b86c34
  have hBridge11 : (-q11EdgeS005G008082E2AtanPositive.hi) = N3.frac (-17918341505495451142719222457584531862392445026574927667803688533594600283680545827308780703670146901442266053695588572492791307002632698472200273373499029436348927) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (17918341505495451142719222457584531862392445026574927667803688533594600283680545827308780703670146901442266053695588572492791307002632698472200273373499029436348927) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-734552842653 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (-17918341505495451142719222457584531862392445026574927667803688533594600283680545827308780703670146901442266053695588572492791307002632698472200273373499029436348927 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11879296870892397145756563250648904935822705427786687524642317462771224277906078042510637313977654396624463028636144346422404365943427510157843323683851491919003648 rfl
  have hInt14 : (-17918341505495451142719222457584531862392445026574927667803688533594600283680545827308780703670146901442266053695588572492791307002632698472200273373499029436348927 : Int) * 1099511627776 < ((-734552842653 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14941680044273288519866919876188477617744342327710982742548754094526457525823235304031566286428037864288318517453745433302757008048260419304940676316148508080996351 rfl
  have hBridge15 : (rdn (-q11EdgeS005G008082E2AtanPositive.hi)) = N3.frac (-734552842653) 1099511627776 := root129_rdn_cert (-734552842653 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G008082E2AtanPositive.lo) = N3.frac (-17918341505471057606286762169839864940811687240308664441376168579031151316752472383984046672022692968288434916475385890099701302167680575928187485867495927932667393) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (17918341505471057606286762169839864940811687240308664441376168579031151316752472383984046672022692968288434916475385890099701302167680575928187485867495927932667393) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-734552842651 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (-17918341505471057606286762169839864940811687240308664441376168579031151316752472383984046672022692968288434916475385890099701302167680575928187485867495927932667393 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11879296905794282342749150934013458999461035114501143782230579005265164455832361194923606721514329231329952553214180877251161469345465774379724829701288196971692031 rfl
  have hInt19 : (-17918341505471057606286762169839864940811687240308664441376168579031151316752472383984046672022692968288434916475385890099701302167680575928187485867495927932667393 : Int) * 1099511627776 ≤ (-734552842651 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14941680009371403322874332192823923554106012640996526484960492552032517347896952151618596878891363029582828992875708902473999904646222155083059170298711803028307968 rfl
  have hBridge20 : (rup (-q11EdgeS005G008082E2AtanPositive.lo)) = N3.frac (-734552842651) 1099511627776 := root129_rup_cert (-734552842651 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G008082E2AtanValue.lo = N3.frac (-734552842653) (1099511627776) := by simp only [q11EdgeS005G008082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G008082E2AtanValue.hi = N3.frac (-734552842651) (1099511627776) := by simp only [q11EdgeS005G008082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-734552842653 : Int) * 1099511627776 = (-734552842653 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G008082E2AtanPositive.hi)) = q11EdgeS005G008082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-734552842651 : Int) * 1099511627776 = (-734552842651 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G008082E2AtanPositive.lo)) = q11EdgeS005G008082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G008082E2 : EV := ⟨⟨((-111112237425 : Rat) / 549755813888), ((-222224474845 : Rat) / 1099511627776)⟩, ⟨((414683728099 : Rat) / 1099511627776), ((103670932025 : Rat) / 274877906944)⟩, ⟨((-734552842653 : Rat) / 1099511627776), ((-734552842651 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G008082E2AtU_exact : edge q11EdgeS005G008082E2U q11EdgeS005G008082Y = q11EdgeS005G008082E2 := by
  refine q11Edge082_exact q11EdgeS005G008082E2U q11EdgeS005G008082Y q11EdgeS005G008082E2LogArgument q11EdgeS005G008082E2AtanArgument q11EdgeS005G008082E2LogValue q11EdgeS005G008082E2AtanValue q11EdgeS005G008082E2
    q11EdgeS005G008082E2LogArgument_exact q11EdgeS005G008082E2AtanArgument_exact q11EdgeS005G008082E2LogValue_exact q11EdgeS005G008082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082E2U = N3.frac (-2314990337136800649559) (2562896631539764045000) := by simp only [q11EdgeS005G008082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G008082Y = N3.frac (586726564315000000) (512579326307952809) := by simp only [q11EdgeS005G008082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (2562896631539764045000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-2314990337136800649559 : Int) * 1 < (0 : Int) * 2562896631539764045000 := by decide +kernel
  have hBridge19 : q11EdgeS005G008082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (512579326307952809 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 512579326307952809 ≤ (586726564315000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G008082E2LogValue.lo = N3.frac (414683728099) (549755813888) := by simp only [q11EdgeS005G008082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G008082E2LogValue.hi = N3.frac (103670932025) (137438953472) := by simp only [q11EdgeS005G008082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (414683728099 : Int) * (1099511627776 : Int) = (414683728099 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082E2LogValue.lo) = N3.frac (414683728099) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (103670932025 : Int) * (274877906944 : Int) = (103670932025 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082E2LogValue.hi) = N3.frac (103670932025) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G008082E2AtanValue.lo = N3.frac (-734552842653) (1099511627776) := by simp only [q11EdgeS005G008082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G008082E2AtanValue.hi = N3.frac (-734552842651) (1099511627776) := by simp only [q11EdgeS005G008082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((103670932025 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-171206974919 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082E2LogValue.hi) - (1 : Rat)) = N3.frac (-171206974919) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (704483661791478316597227028480000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-2314990337136800649559 : Int) * (-171206974919 : Int) * (704483661791478316597227028480000 : Int) = (396342492587907583080950621410721 : Int) * 2562896631539764045000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082E2LogValue.hi) - (1 : Rat))) = N3.frac (396342492587907583080950621410721) (704483661791478316597227028480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (586726564315000000 : Int) * (-734552842653 : Int) * (8806045772393478957465337856 : Int) = (-6734088526212679370745234375 : Int) * 512579326307952809 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G008082Y * q11EdgeS005G008082E2AtanValue.lo) = N3.frac (-6734088526212679370745234375) (8806045772393478957465337856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (704483661791478316597227028480000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (704483661791478316597227028480000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((396342492587907583080950621410721 : Int) * 8806045772393478957465337856 + (-6734088526212679370745234375 : Int) * 704483661791478316597227028480000) * (704483661791478316597227028480000 : Int) = (-142384589509106766578668128589279 : Int) * 704483661791478316597227028480000 * 8806045772393478957465337856 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082E2AtanValue.lo)) = N3.frac (-142384589509106766578668128589279) (704483661791478316597227028480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((414683728099 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-684827899677 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082E2LogValue.lo) - (1 : Rat)) = N3.frac (-684827899677) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2817934647165913266388908113920000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-2314990337136800649559 : Int) * (-684827899677 : Int) * (2817934647165913266388908113920000 : Int) = (1585369970353945322660939286292443 : Int) * 2562896631539764045000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082E2LogValue.lo) - (1 : Rat))) = N3.frac (1585369970353945322660939286292443) (2817934647165913266388908113920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (586726564315000000 : Int) * (-734552842651 : Int) * (8806045772393478957465337856 : Int) = (-6734088526194344165610390625 : Int) * 512579326307952809 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G008082Y * q11EdgeS005G008082E2AtanValue.hi) = N3.frac (-6734088526194344165610390625) (8806045772393478957465337856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2817934647165913266388908113920000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2817934647165913266388908113920000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1585369970353945322660939286292443 : Int) * 8806045772393478957465337856 + (-6734088526194344165610390625 : Int) * 2817934647165913266388908113920000) * (2817934647165913266388908113920000 : Int) = (-569538358028244810334385713707557 : Int) * 2817934647165913266388908113920000 * 8806045772393478957465337856 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082E2AtanValue.hi)) = N3.frac (-569538358028244810334385713707557) (2817934647165913266388908113920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (704483661791478316597227028480000 : Nat) := by decide +kernel
  have hInt79 : (-222224474850 : Int) * 704483661791478316597227028480000 ≤ (-142384589509106766578668128589279 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-142384589509106766578668128589279 : Int) * 1099511627776 < ((-222224474850 : Int)+1) * 704483661791478316597227028480000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082E2AtanValue.lo))) = N3.frac (-222224474850) 1099511627776 := root129_rdn_cert (-222224474850 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2817934647165913266388908113920000 : Nat) := by decide +kernel
  have hInt83 : ((-222224474845 : Int)-1) * 2817934647165913266388908113920000 < (-569538358028244810334385713707557 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-569538358028244810334385713707557 : Int) * 1099511627776 ≤ (-222224474845 : Int) * 2817934647165913266388908113920000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082E2AtanValue.hi))) = N3.frac (-222224474845) 1099511627776 := root129_rup_cert (-222224474845 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G008082E2.g.lo = N3.frac (-111112237425) (549755813888) := by simp only [q11EdgeS005G008082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-222224474850 : Int) * 549755813888 = (-111112237425 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082E2AtanValue.lo))) = q11EdgeS005G008082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G008082E2.g.hi = N3.frac (-222224474845) (1099511627776) := by simp only [q11EdgeS005G008082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-222224474845 : Int) * 1099511627776 = (-222224474845 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082E2AtanValue.hi))) = q11EdgeS005G008082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G008082E2.l.lo = N3.frac (414683728099) (1099511627776) := by simp only [q11EdgeS005G008082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (414683728099 : Int) * 1099511627776 = (414683728099 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082E2LogValue.lo) = q11EdgeS005G008082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G008082E2.l.hi = N3.frac (103670932025) (274877906944) := by simp only [q11EdgeS005G008082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (103670932025 : Int) * 274877906944 = (103670932025 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082E2LogValue.hi) = q11EdgeS005G008082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G008082E2.a.lo = N3.frac (-734552842653) (1099511627776) := by simp only [q11EdgeS005G008082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-734552842653 : Int) * 1099511627776 = (-734552842653 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G008082E2AtanValue.lo = q11EdgeS005G008082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G008082E2.a.hi = N3.frac (-734552842651) (1099511627776) := by simp only [q11EdgeS005G008082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-734552842651 : Int) * 1099511627776 = (-734552842651 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G008082E2AtanValue.hi = q11EdgeS005G008082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G008082E2_exact : edge (q11EdgeS005G008082X - 2) q11EdgeS005G008082Y = q11EdgeS005G008082E2 := by
  rw [q11EdgeS005G008082E2U_exact]
  exact q11EdgeS005G008082E2AtU_exact

end Li2Lean.P0.Q11Data
end
