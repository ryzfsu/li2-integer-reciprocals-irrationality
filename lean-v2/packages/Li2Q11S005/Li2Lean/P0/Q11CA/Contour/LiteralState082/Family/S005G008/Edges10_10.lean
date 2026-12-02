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

def q11EdgeS005G008082F01U : Rat := ((6655147873252373507941 : Rat) / 2562896631539764045000)
def q11EdgeS005G008082F01LogArgument : Rat := ((52897194746677685943694506906496445990059481 : Rat) / 6568439143957869066222210014274762025000000)
def q11EdgeS005G008082F01AtanArgument : Rat := ((6655147873252373507941 : Rat) / 2933632821575000000000)
theorem q11EdgeS005G008082F01U_exact : q11EdgeS005G008082X + frequencyEdge 1 = q11EdgeS005G008082F01U := by
  have hBridge1 : q11EdgeS005G008082X = N3.frac (2810802925942727440441) (2562896631539764045000) := by simp only [q11EdgeS005G008082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((2810802925942727440441 : Int) * 2 + (3 : Int) * 2562896631539764045000) * (2562896631539764045000 : Int) = (6655147873252373507941 : Int) * 2562896631539764045000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G008082X + frequencyEdge 1) = N3.frac (6655147873252373507941) (2562896631539764045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G008082F01U = N3.frac (6655147873252373507941) (2562896631539764045000) := by simp only [q11EdgeS005G008082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6655147873252373507941 : Int) * 2562896631539764045000 = (6655147873252373507941 : Int) * 2562896631539764045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G008082X + frequencyEdge 1) = q11EdgeS005G008082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G008082F01LogArgument_exact : q11EdgeS005G008082F01U ^ 2 + q11EdgeS005G008082Y ^ 2 = q11EdgeS005G008082F01LogArgument := by
  have hBridge1 : q11EdgeS005G008082F01U = N3.frac (6655147873252373507941) (2562896631539764045000) := by simp only [q11EdgeS005G008082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6655147873252373507941 : Int) * (6655147873252373507941 : Int) * (6568439143957869066222210014274762025000000 : Int) = (44290993214855590158213881906496445990059481 : Int) * 2562896631539764045000 * 2562896631539764045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082F01U * q11EdgeS005G008082F01U) = N3.frac (44290993214855590158213881906496445990059481) (6568439143957869066222210014274762025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F01U ^ 2) = (q11EdgeS005G008082F01U * q11EdgeS005G008082F01U) := pow_two q11EdgeS005G008082F01U
  have hBridge8 : (q11EdgeS005G008082F01U ^ 2) = N3.frac (44290993214855590158213881906496445990059481) (6568439143957869066222210014274762025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((44290993214855590158213881906496445990059481 : Int) * 262737565758314762648888400570990481 + (344248061272883831419225000000000000 : Int) * 6568439143957869066222210014274762025000000) * (6568439143957869066222210014274762025000000 : Int) = (52897194746677685943694506906496445990059481 : Int) * 6568439143957869066222210014274762025000000 * 262737565758314762648888400570990481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G008082F01U ^ 2) + (q11EdgeS005G008082Y ^ 2)) = N3.frac (52897194746677685943694506906496445990059481) (6568439143957869066222210014274762025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G008082F01LogArgument = N3.frac (52897194746677685943694506906496445990059481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (52897194746677685943694506906496445990059481 : Int) * 6568439143957869066222210014274762025000000 = (52897194746677685943694506906496445990059481 : Int) * 6568439143957869066222210014274762025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G008082F01U ^ 2) + (q11EdgeS005G008082Y ^ 2)) = q11EdgeS005G008082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G008082F01AtanArgument_exact : q11EdgeS005G008082F01U / q11EdgeS005G008082Y = q11EdgeS005G008082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G008082F01U = N3.frac (6655147873252373507941) (2562896631539764045000) := by simp only [q11EdgeS005G008082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082Y = N3.frac (586726564315000000) (512579326307952809) := by simp only [q11EdgeS005G008082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (586726564315000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (6655147873252373507941 : Int) * 512579326307952809 * (2933632821575000000000 : Int) = (6655147873252373507941 : Int) * 2562896631539764045000 * (586726564315000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082F01U / q11EdgeS005G008082Y) = N3.frac (6655147873252373507941) (2933632821575000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G008082F01AtanArgument = N3.frac (6655147873252373507941) (2933632821575000000000) := by simp only [q11EdgeS005G008082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6655147873252373507941 : Int) * 2933632821575000000000 = (6655147873252373507941 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G008082F01U / q11EdgeS005G008082Y) = q11EdgeS005G008082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G008082F01LogK : Int := 3
def q11EdgeS005G008082F01LogDown : Rat := ((553414207565 : Rat) / 549755813888)
def q11EdgeS005G008082F01LogUp : Rat := ((1106828415131 : Rat) / 1099511627776)
def q11EdgeS005G008082F01LogY : Rat := ((3658393677 : Rat) / 1103170021453)
theorem q11EdgeS005G008082F01LogK_exact : logRed q11EdgeS005G008082F01LogArgument = q11EdgeS005G008082F01LogK := by
  have hBridge1 : q11EdgeS005G008082F01LogArgument = N3.frac (52897194746677685943694506906496445990059481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (6568439143957869066222210014274762025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-1426848188250419614065287532011917865221079 : Int) * 52897194746677685943694506906496445990059481 + (11490746101721177210843010551467890493592417 : Int) * 6568439143957869066222210014274762025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G008082F01LogArgument.num = (52897194746677685943694506906496445990059481 : Int) ∧ q11EdgeS005G008082F01LogArgument.den = (6568439143957869066222210014274762025000000 : Nat) := N3.canonical hInt2 (-1426848188250419614065287532011917865221079) (11490746101721177210843010551467890493592417) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 52897194746677685943694506906496445990059481 := by decide +kernel
  have hInt6 : (52897194746677685943694506906496445990059481 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 52897194746677685943694506906496445990059481 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6568439143957869066222210014274762025000000 := by decide +kernel
  have hInt9 : (6568439143957869066222210014274762025000000 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 6568439143957869066222210014274762025000000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (52547513151662952529777680114198096200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (52897194746677685943694506906496445990059481 : Int) * 1 * (52547513151662952529777680114198096200000000 : Int) = (52897194746677685943694506906496445990059481 : Int) * 6568439143957869066222210014274762025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082F01LogArgument / pow2z (3 : Int)) = N3.frac (52897194746677685943694506906496445990059481) (52547513151662952529777680114198096200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (52547513151662952529777680114198096200000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (52897194746677685943694506906496445990059481 : Int) * 3 ≤ (4 : Int) * 52547513151662952529777680114198096200000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G008082F01LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (52547513151662952529777680114198096200000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 52547513151662952529777680114198096200000000 ≤ (52897194746677685943694506906496445990059481 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G008082F01LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 142 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G008082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G008082F01LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 52897194746677685943694506906496445990059481 : Int) - (Nat.log2 6568439143957869066222210014274762025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G008082F01LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS005G008082F01LogDown_exact : rdn (q11EdgeS005G008082F01LogArgument / pow2z q11EdgeS005G008082F01LogK) = q11EdgeS005G008082F01LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G008082F01LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G008082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G008082F01LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F01LogArgument = N3.frac (52897194746677685943694506906496445990059481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (52547513151662952529777680114198096200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (52897194746677685943694506906496445990059481 : Int) * 1 * (52547513151662952529777680114198096200000000 : Int) = (52897194746677685943694506906496445990059481 : Int) * 6568439143957869066222210014274762025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082F01LogArgument / pow2z q11EdgeS005G008082F01LogK) = N3.frac (52897194746677685943694506906496445990059481) (52547513151662952529777680114198096200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (52547513151662952529777680114198096200000000 : Nat) := by decide +kernel
  have hInt17 : (1106828415130 : Int) * 52547513151662952529777680114198096200000000 ≤ (52897194746677685943694506906496445990059481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (52897194746677685943694506906496445990059481 : Int) * 1099511627776 < ((1106828415130 : Int)+1) * 52547513151662952529777680114198096200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G008082F01LogArgument / pow2z q11EdgeS005G008082F01LogK)) = N3.frac (1106828415130) 1099511627776 := root129_rdn_cert (1106828415130 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G008082F01LogDown = N3.frac (553414207565) (549755813888) := by simp only [q11EdgeS005G008082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1106828415130 : Int) * 549755813888 = (553414207565 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G008082F01LogArgument / pow2z q11EdgeS005G008082F01LogK)) = q11EdgeS005G008082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G008082F01LogUp_exact : rup (q11EdgeS005G008082F01LogArgument / pow2z q11EdgeS005G008082F01LogK) = q11EdgeS005G008082F01LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G008082F01LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G008082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G008082F01LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F01LogArgument = N3.frac (52897194746677685943694506906496445990059481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (52547513151662952529777680114198096200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (52897194746677685943694506906496445990059481 : Int) * 1 * (52547513151662952529777680114198096200000000 : Int) = (52897194746677685943694506906496445990059481 : Int) * 6568439143957869066222210014274762025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082F01LogArgument / pow2z q11EdgeS005G008082F01LogK) = N3.frac (52897194746677685943694506906496445990059481) (52547513151662952529777680114198096200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (52547513151662952529777680114198096200000000 : Nat) := by decide +kernel
  have hInt17 : ((1106828415131 : Int)-1) * 52547513151662952529777680114198096200000000 < (52897194746677685943694506906496445990059481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (52897194746677685943694506906496445990059481 : Int) * 1099511627776 ≤ (1106828415131 : Int) * 52547513151662952529777680114198096200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G008082F01LogArgument / pow2z q11EdgeS005G008082F01LogK)) = N3.frac (1106828415131) 1099511627776 := root129_rup_cert (1106828415131 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G008082F01LogUp = N3.frac (1106828415131) (1099511627776) := by simp only [q11EdgeS005G008082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1106828415131 : Int) * 1099511627776 = (1106828415131 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G008082F01LogArgument / pow2z q11EdgeS005G008082F01LogK)) = q11EdgeS005G008082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G008082F01LogY_exact : logCoordinate q11EdgeS005G008082F01LogDown = q11EdgeS005G008082F01LogY := by
  have hBridge1 : q11EdgeS005G008082F01LogDown = N3.frac (553414207565) (549755813888) := by simp only [q11EdgeS005G008082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((553414207565 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (3658393677 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G008082F01LogDown - (1 : Rat)) = N3.frac (3658393677) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((553414207565 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1103170021453 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G008082F01LogDown + (1 : Rat)) = N3.frac (1103170021453) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1103170021453 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1103170021453 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3658393677 : Int) * 549755813888 * (1103170021453 : Int) = (3658393677 : Int) * 549755813888 * (1103170021453 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G008082F01LogDown - (1 : Rat)) / (q11EdgeS005G008082F01LogDown + (1 : Rat))) = N3.frac (3658393677) (1103170021453) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G008082F01LogDown = ((q11EdgeS005G008082F01LogDown - (1 : Rat)) / (q11EdgeS005G008082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G008082F01LogDown = N3.frac (3658393677) (1103170021453) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G008082F01LogY = N3.frac (3658393677) (1103170021453) := by simp only [q11EdgeS005G008082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1103170021453 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1103170021453 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3658393677 : Int) * 1103170021453 = (3658393677 : Int) * 1103170021453 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G008082F01LogDown = q11EdgeS005G008082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G008082F01LogH0 : Rat := ((1027748462415956304436553232062287293783948743864840519405052512910336064283615739588960776504618773637128359510559719285868 : Rat) / 1027744694832967386465591967116105493995868892472848250534260344660259750962009323644038523081575691911146427642638237393865)
def q11EdgeS005G008082F01LogH1 : Rat := ((844506908243465035373754768138731751474898244522010751846751755604331916114950709758744399529417921 : Rat) / 2533504007195815900462885252954426609706760654583215737414259052683864276108806457542283094799753955)
def q11EdgeS005G008082F01LogH2 : Rat := ((138787018218756777037924160568522383519918982713729752833449746450248472928 : Rat) / 693929639956874127327387896876203019705957071560829728897505916877818996665)
def q11EdgeS005G008082F01LogH3 : Rat := ((16291692548820908072101865602085306343995646095911 : Rat) / 114040872367199361737930705980085080032917515329437)
def q11EdgeS005G008082F01LogH4 : Rat := ((13386945513157400504766260 : Rat) / 120481425527028635542889691)
def q11EdgeS005G008082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G008082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G008082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G008082F01LogP1 : Rat := ((13383844295913580329 : Rat) / 1216984096232612480231209)
def q11EdgeS005G008082F01LogP2 : Rat := ((179127288137258480774456375127535748241 : Rat) / 1481050290483108593999100077663442597830097601681)
def q11EdgeS005G008082F01LogP3 : Rat := ((2397411733578315261682889538001017251489025660932273951289 : Rat) / 1802414649238634096954254277600527323911576809248908386746768615267062329)
def q11EdgeS005G008082F01LogP4 : Rat := ((32086585355408422851096910846324075763335603690127038907540339829391734594081 : Rat) / 2193509962940100346721112773120715679399792774530922716375981863795553485808490439430548134025761)
def q11EdgeS005G008082F01LogP5 : Rat := ((429441862384327240776081633600374336948135407194976784464566683964912344609252637378236201432649 : Rat) / 2669466739825889315495044070431442841547711409020385066322754141974700651849374866607892267744352446522458253617242175049)
def q11EdgeS005G008082F01LogP6 : Rat := ((5747583020298982876797497949388525253583197221746226390655271300729360983552723559232692742606956871732004744761521 : Rat) / 3248698567790028385259414617865378468175259043806603222638627941701831259855947078500054595111023842742904193388678573293467744163330957570904241)
theorem q11EdgeS005G008082F01LogH6_exact : hsum (q11EdgeS005G008082F01LogY ^ 2) 6 0 = q11EdgeS005G008082F01LogH6 := by
  have hBridge1 : q11EdgeS005G008082F01LogY = N3.frac (3658393677) (1103170021453) := by simp only [q11EdgeS005G008082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1103170021453 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1103170021453 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1216984096232612480231209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3658393677 : Int) * (3658393677 : Int) * (1216984096232612480231209 : Int) = (13383844295913580329 : Int) * 1103170021453 * 1103170021453 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogY) = N3.frac (13383844295913580329) (1216984096232612480231209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F01LogY ^ 2) = (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogY) := pow_two q11EdgeS005G008082F01LogY
  have hBridge8 : (q11EdgeS005G008082F01LogY ^ 2) = N3.frac (13383844295913580329) (1216984096232612480231209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G008082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G008082F01LogH5_exact : hsum (q11EdgeS005G008082F01LogY ^ 2) 5 1 = q11EdgeS005G008082F01LogH5 := by
  have hBridge1 : q11EdgeS005G008082F01LogY = N3.frac (3658393677) (1103170021453) := by simp only [q11EdgeS005G008082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1103170021453 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1103170021453 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1216984096232612480231209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3658393677 : Int) * (3658393677 : Int) * (1216984096232612480231209 : Int) = (13383844295913580329 : Int) * 1103170021453 * 1103170021453 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogY) = N3.frac (13383844295913580329) (1216984096232612480231209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F01LogY ^ 2) = (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogY) := pow_two q11EdgeS005G008082F01LogY
  have hBridge8 : (q11EdgeS005G008082F01LogY ^ 2) = N3.frac (13383844295913580329) (1216984096232612480231209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1216984096232612480231209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13383844295913580329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1216984096232612480231209 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082F01LogY ^ 2) * q11EdgeS005G008082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G008082F01LogY ^ 2) * q11EdgeS005G008082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G008082F01LogY ^ 2) * q11EdgeS005G008082F01LogH6)) = q11EdgeS005G008082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082F01LogY ^ 2) 5 0 q11EdgeS005G008082F01LogH6 q11EdgeS005G008082F01LogH5 q11EdgeS005G008082F01LogH6_exact hBridge32
theorem q11EdgeS005G008082F01LogH4_exact : hsum (q11EdgeS005G008082F01LogY ^ 2) 4 2 = q11EdgeS005G008082F01LogH4 := by
  have hBridge1 : q11EdgeS005G008082F01LogY = N3.frac (3658393677) (1103170021453) := by simp only [q11EdgeS005G008082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1103170021453 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1103170021453 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1216984096232612480231209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3658393677 : Int) * (3658393677 : Int) * (1216984096232612480231209 : Int) = (13383844295913580329 : Int) * 1103170021453 * 1103170021453 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogY) = N3.frac (13383844295913580329) (1216984096232612480231209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F01LogY ^ 2) = (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogY) := pow_two q11EdgeS005G008082F01LogY
  have hBridge8 : (q11EdgeS005G008082F01LogY ^ 2) = N3.frac (13383844295913580329) (1216984096232612480231209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F01LogH4 = N3.frac (13386945513157400504766260) (120481425527028635542889691) := by simp only [q11EdgeS005G008082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1216984096232612480231209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13386825058558737282543299 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13383844295913580329 : Int) * (1 : Int) * (13386825058558737282543299 : Int) = (13383844295913580329 : Int) * 1216984096232612480231209 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082F01LogY ^ 2) * q11EdgeS005G008082F01LogH5) = N3.frac (13383844295913580329) (13386825058558737282543299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13386825058558737282543299 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (120481425527028635542889691 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13386825058558737282543299 + (13383844295913580329 : Int) * 9) * (120481425527028635542889691 : Int) = (13386945513157400504766260 : Int) * 9 * 13386825058558737282543299 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G008082F01LogY ^ 2) * q11EdgeS005G008082F01LogH5)) = N3.frac (13386945513157400504766260) (120481425527028635542889691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (120481425527028635542889691 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (120481425527028635542889691 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13386945513157400504766260 : Int) * 120481425527028635542889691 = (13386945513157400504766260 : Int) * 120481425527028635542889691 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G008082F01LogY ^ 2) * q11EdgeS005G008082F01LogH5)) = q11EdgeS005G008082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082F01LogY ^ 2) 4 1 q11EdgeS005G008082F01LogH5 q11EdgeS005G008082F01LogH4 q11EdgeS005G008082F01LogH5_exact hBridge32
theorem q11EdgeS005G008082F01LogH3_exact : hsum (q11EdgeS005G008082F01LogY ^ 2) 3 3 = q11EdgeS005G008082F01LogH3 := by
  have hBridge1 : q11EdgeS005G008082F01LogY = N3.frac (3658393677) (1103170021453) := by simp only [q11EdgeS005G008082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1103170021453 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1103170021453 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1216984096232612480231209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3658393677 : Int) * (3658393677 : Int) * (1216984096232612480231209 : Int) = (13383844295913580329 : Int) * 1103170021453 * 1103170021453 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogY) = N3.frac (13383844295913580329) (1216984096232612480231209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F01LogY ^ 2) = (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogY) := pow_two q11EdgeS005G008082F01LogY
  have hBridge8 : (q11EdgeS005G008082F01LogY ^ 2) = N3.frac (13383844295913580329) (1216984096232612480231209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F01LogH3 = N3.frac (16291692548820908072101865602085306343995646095911) (114040872367199361737930705980085080032917515329437) := by simp only [q11EdgeS005G008082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082F01LogH4 = N3.frac (13386945513157400504766260) (120481425527028635542889691) := by simp only [q11EdgeS005G008082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1216984096232612480231209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (120481425527028635542889691 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16291553195314194533990100854297868576131073618491 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13383844295913580329 : Int) * (13386945513157400504766260 : Int) * (16291553195314194533990100854297868576131073618491 : Int) = (19907643816219730252106826776823980653211060 : Int) * 1216984096232612480231209 * 120481425527028635542889691 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082F01LogY ^ 2) * q11EdgeS005G008082F01LogH4) = N3.frac (19907643816219730252106826776823980653211060) (16291553195314194533990100854297868576131073618491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16291553195314194533990100854297868576131073618491 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (114040872367199361737930705980085080032917515329437 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16291553195314194533990100854297868576131073618491 + (19907643816219730252106826776823980653211060 : Int) * 7) * (114040872367199361737930705980085080032917515329437 : Int) = (16291692548820908072101865602085306343995646095911 : Int) * 7 * 16291553195314194533990100854297868576131073618491 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G008082F01LogY ^ 2) * q11EdgeS005G008082F01LogH4)) = N3.frac (16291692548820908072101865602085306343995646095911) (114040872367199361737930705980085080032917515329437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (114040872367199361737930705980085080032917515329437 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (114040872367199361737930705980085080032917515329437 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16291692548820908072101865602085306343995646095911 : Int) * 114040872367199361737930705980085080032917515329437 = (16291692548820908072101865602085306343995646095911 : Int) * 114040872367199361737930705980085080032917515329437 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G008082F01LogY ^ 2) * q11EdgeS005G008082F01LogH4)) = q11EdgeS005G008082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082F01LogY ^ 2) 3 2 q11EdgeS005G008082F01LogH4 q11EdgeS005G008082F01LogH3 q11EdgeS005G008082F01LogH4_exact hBridge32
theorem q11EdgeS005G008082F01LogH2_exact : hsum (q11EdgeS005G008082F01LogY ^ 2) 2 4 = q11EdgeS005G008082F01LogH2 := by
  have hBridge1 : q11EdgeS005G008082F01LogY = N3.frac (3658393677) (1103170021453) := by simp only [q11EdgeS005G008082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1103170021453 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1103170021453 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1216984096232612480231209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3658393677 : Int) * (3658393677 : Int) * (1216984096232612480231209 : Int) = (13383844295913580329 : Int) * 1103170021453 * 1103170021453 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogY) = N3.frac (13383844295913580329) (1216984096232612480231209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F01LogY ^ 2) = (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogY) := pow_two q11EdgeS005G008082F01LogY
  have hBridge8 : (q11EdgeS005G008082F01LogY ^ 2) = N3.frac (13383844295913580329) (1216984096232612480231209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F01LogH2 = N3.frac (138787018218756777037924160568522383519918982713729752833449746450248472928) (693929639956874127327387896876203019705957071560829728897505916877818996665) := by simp only [q11EdgeS005G008082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082F01LogH3 = N3.frac (16291692548820908072101865602085306343995646095911) (114040872367199361737930705980085080032917515329437) := by simp only [q11EdgeS005G008082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1216984096232612480231209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (114040872367199361737930705980085080032917515329437 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (138785927991374825465477579375240603941191414312165945779501183375563799333 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13383844295913580329 : Int) * (16291692548820908072101865602085306343995646095911 : Int) * (138785927991374825465477579375240603941191414312165945779501183375563799333 : Int) = (218045476390314489316238656355915745513680312761410789712614936934719 : Int) * 1216984096232612480231209 * 114040872367199361737930705980085080032917515329437 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082F01LogY ^ 2) * q11EdgeS005G008082F01LogH3) = N3.frac (218045476390314489316238656355915745513680312761410789712614936934719) (138785927991374825465477579375240603941191414312165945779501183375563799333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (138785927991374825465477579375240603941191414312165945779501183375563799333 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (693929639956874127327387896876203019705957071560829728897505916877818996665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 138785927991374825465477579375240603941191414312165945779501183375563799333 + (218045476390314489316238656355915745513680312761410789712614936934719 : Int) * 5) * (693929639956874127327387896876203019705957071560829728897505916877818996665 : Int) = (138787018218756777037924160568522383519918982713729752833449746450248472928 : Int) * 5 * 138785927991374825465477579375240603941191414312165945779501183375563799333 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G008082F01LogY ^ 2) * q11EdgeS005G008082F01LogH3)) = N3.frac (138787018218756777037924160568522383519918982713729752833449746450248472928) (693929639956874127327387896876203019705957071560829728897505916877818996665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (693929639956874127327387896876203019705957071560829728897505916877818996665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (693929639956874127327387896876203019705957071560829728897505916877818996665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (138787018218756777037924160568522383519918982713729752833449746450248472928 : Int) * 693929639956874127327387896876203019705957071560829728897505916877818996665 = (138787018218756777037924160568522383519918982713729752833449746450248472928 : Int) * 693929639956874127327387896876203019705957071560829728897505916877818996665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G008082F01LogY ^ 2) * q11EdgeS005G008082F01LogH3)) = q11EdgeS005G008082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082F01LogY ^ 2) 2 3 q11EdgeS005G008082F01LogH3 q11EdgeS005G008082F01LogH2 q11EdgeS005G008082F01LogH3_exact hBridge32
theorem q11EdgeS005G008082F01LogH1_exact : hsum (q11EdgeS005G008082F01LogY ^ 2) 1 5 = q11EdgeS005G008082F01LogH1 := by
  have hBridge1 : q11EdgeS005G008082F01LogY = N3.frac (3658393677) (1103170021453) := by simp only [q11EdgeS005G008082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1103170021453 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1103170021453 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1216984096232612480231209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3658393677 : Int) * (3658393677 : Int) * (1216984096232612480231209 : Int) = (13383844295913580329 : Int) * 1103170021453 * 1103170021453 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogY) = N3.frac (13383844295913580329) (1216984096232612480231209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F01LogY ^ 2) = (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogY) := pow_two q11EdgeS005G008082F01LogY
  have hBridge8 : (q11EdgeS005G008082F01LogY ^ 2) = N3.frac (13383844295913580329) (1216984096232612480231209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F01LogH1 = N3.frac (844506908243465035373754768138731751474898244522010751846751755604331916114950709758744399529417921) (2533504007195815900462885252954426609706760654583215737414259052683864276108806457542283094799753955) := by simp only [q11EdgeS005G008082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082F01LogH2 = N3.frac (138787018218756777037924160568522383519918982713729752833449746450248472928) (693929639956874127327387896876203019705957071560829728897505916877818996665) := by simp only [q11EdgeS005G008082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1216984096232612480231209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (693929639956874127327387896876203019705957071560829728897505916877818996665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (844501335731938633487628417651475536568920218194405245804753017561288092036268819180761031599917985 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13383844295913580329 : Int) * (138787018218756777037924160568522383519918982713729752833449746450248472928 : Int) * (844501335731938633487628417651475536568920218194405245804753017561288092036268819180761031599917985 : Int) = (1857503842133962042116829085404968659342109201835347332912681014608026227296859327789309833312 : Int) * 1216984096232612480231209 * 693929639956874127327387896876203019705957071560829728897505916877818996665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082F01LogY ^ 2) * q11EdgeS005G008082F01LogH2) = N3.frac (1857503842133962042116829085404968659342109201835347332912681014608026227296859327789309833312) (844501335731938633487628417651475536568920218194405245804753017561288092036268819180761031599917985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (844501335731938633487628417651475536568920218194405245804753017561288092036268819180761031599917985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2533504007195815900462885252954426609706760654583215737414259052683864276108806457542283094799753955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 844501335731938633487628417651475536568920218194405245804753017561288092036268819180761031599917985 + (1857503842133962042116829085404968659342109201835347332912681014608026227296859327789309833312 : Int) * 3) * (2533504007195815900462885252954426609706760654583215737414259052683864276108806457542283094799753955 : Int) = (844506908243465035373754768138731751474898244522010751846751755604331916114950709758744399529417921 : Int) * 3 * 844501335731938633487628417651475536568920218194405245804753017561288092036268819180761031599917985 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G008082F01LogY ^ 2) * q11EdgeS005G008082F01LogH2)) = N3.frac (844506908243465035373754768138731751474898244522010751846751755604331916114950709758744399529417921) (2533504007195815900462885252954426609706760654583215737414259052683864276108806457542283094799753955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2533504007195815900462885252954426609706760654583215737414259052683864276108806457542283094799753955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2533504007195815900462885252954426609706760654583215737414259052683864276108806457542283094799753955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (844506908243465035373754768138731751474898244522010751846751755604331916114950709758744399529417921 : Int) * 2533504007195815900462885252954426609706760654583215737414259052683864276108806457542283094799753955 = (844506908243465035373754768138731751474898244522010751846751755604331916114950709758744399529417921 : Int) * 2533504007195815900462885252954426609706760654583215737414259052683864276108806457542283094799753955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G008082F01LogY ^ 2) * q11EdgeS005G008082F01LogH2)) = q11EdgeS005G008082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082F01LogY ^ 2) 1 4 q11EdgeS005G008082F01LogH2 q11EdgeS005G008082F01LogH1 q11EdgeS005G008082F01LogH2_exact hBridge32
theorem q11EdgeS005G008082F01LogH0_exact : hsum (q11EdgeS005G008082F01LogY ^ 2) 0 6 = q11EdgeS005G008082F01LogH0 := by
  have hBridge1 : q11EdgeS005G008082F01LogY = N3.frac (3658393677) (1103170021453) := by simp only [q11EdgeS005G008082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1103170021453 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1103170021453 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1216984096232612480231209 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3658393677 : Int) * (3658393677 : Int) * (1216984096232612480231209 : Int) = (13383844295913580329 : Int) * 1103170021453 * 1103170021453 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogY) = N3.frac (13383844295913580329) (1216984096232612480231209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F01LogY ^ 2) = (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogY) := pow_two q11EdgeS005G008082F01LogY
  have hBridge8 : (q11EdgeS005G008082F01LogY ^ 2) = N3.frac (13383844295913580329) (1216984096232612480231209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F01LogH0 = N3.frac (1027748462415956304436553232062287293783948743864840519405052512910336064283615739588960776504618773637128359510559719285868) (1027744694832967386465591967116105493995868892472848250534260344660259750962009323644038523081575691911146427642638237393865) := by simp only [q11EdgeS005G008082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082F01LogH1 = N3.frac (844506908243465035373754768138731751474898244522010751846751755604331916114950709758744399529417921) (2533504007195815900462885252954426609706760654583215737414259052683864276108806457542283094799753955) := by simp only [q11EdgeS005G008082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1216984096232612480231209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2533504007195815900462885252954426609706760654583215737414259052683864276108806457542283094799753955 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1027744694832967386465591967116105493995868892472848250534260344660259750962009323644038523081575691911146427642638237393865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13383844295913580329 : Int) * (844506908243465035373754768138731751474898244522010751846751755604331916114950709758744399529417921 : Int) * (1027744694832967386465591967116105493995868892472848250534260344660259750962009323644038523081575691911146427642638237393865 : Int) = (3767582988917970961264946181799788079851391992268870792168250076313321606415944922253423043081725981931867921481892003 : Int) * 1216984096232612480231209 * 2533504007195815900462885252954426609706760654583215737414259052683864276108806457542283094799753955 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082F01LogY ^ 2) * q11EdgeS005G008082F01LogH1) = N3.frac (3767582988917970961264946181799788079851391992268870792168250076313321606415944922253423043081725981931867921481892003) (1027744694832967386465591967116105493995868892472848250534260344660259750962009323644038523081575691911146427642638237393865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1027744694832967386465591967116105493995868892472848250534260344660259750962009323644038523081575691911146427642638237393865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1027744694832967386465591967116105493995868892472848250534260344660259750962009323644038523081575691911146427642638237393865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1027744694832967386465591967116105493995868892472848250534260344660259750962009323644038523081575691911146427642638237393865 + (3767582988917970961264946181799788079851391992268870792168250076313321606415944922253423043081725981931867921481892003 : Int) * 1) * (1027744694832967386465591967116105493995868892472848250534260344660259750962009323644038523081575691911146427642638237393865 : Int) = (1027748462415956304436553232062287293783948743864840519405052512910336064283615739588960776504618773637128359510559719285868 : Int) * 1 * 1027744694832967386465591967116105493995868892472848250534260344660259750962009323644038523081575691911146427642638237393865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G008082F01LogY ^ 2) * q11EdgeS005G008082F01LogH1)) = N3.frac (1027748462415956304436553232062287293783948743864840519405052512910336064283615739588960776504618773637128359510559719285868) (1027744694832967386465591967116105493995868892472848250534260344660259750962009323644038523081575691911146427642638237393865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1027744694832967386465591967116105493995868892472848250534260344660259750962009323644038523081575691911146427642638237393865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1027744694832967386465591967116105493995868892472848250534260344660259750962009323644038523081575691911146427642638237393865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1027748462415956304436553232062287293783948743864840519405052512910336064283615739588960776504618773637128359510559719285868 : Int) * 1027744694832967386465591967116105493995868892472848250534260344660259750962009323644038523081575691911146427642638237393865 = (1027748462415956304436553232062287293783948743864840519405052512910336064283615739588960776504618773637128359510559719285868 : Int) * 1027744694832967386465591967116105493995868892472848250534260344660259750962009323644038523081575691911146427642638237393865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G008082F01LogY ^ 2) * q11EdgeS005G008082F01LogH1)) = q11EdgeS005G008082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082F01LogY ^ 2) 0 5 q11EdgeS005G008082F01LogH1 q11EdgeS005G008082F01LogH0 q11EdgeS005G008082F01LogH1_exact hBridge32
theorem q11EdgeS005G008082F01LogP0_exact : (q11EdgeS005G008082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G008082F01LogP0 := by
  have hBridge1 : q11EdgeS005G008082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G008082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G008082F01LogP1_exact : (q11EdgeS005G008082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G008082F01LogP1 := by
  have hBridge1 : q11EdgeS005G008082F01LogP1 = N3.frac (13383844295913580329) (1216984096232612480231209) := by simp only [q11EdgeS005G008082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082F01LogY = N3.frac (3658393677) (1103170021453) := by simp only [q11EdgeS005G008082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1103170021453 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1103170021453 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1216984096232612480231209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3658393677 : Int) * (3658393677 : Int) * (1216984096232612480231209 : Int) = (13383844295913580329 : Int) * 1103170021453 * 1103170021453 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogY) = N3.frac (13383844295913580329) (1216984096232612480231209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F01LogY ^ 2) = (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogY) := pow_two q11EdgeS005G008082F01LogY
  have hBridge10 : (q11EdgeS005G008082F01LogY ^ 2) = N3.frac (13383844295913580329) (1216984096232612480231209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1216984096232612480231209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1216984096232612480231209 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (13383844295913580329 : Int) * (1216984096232612480231209 : Int) = (13383844295913580329 : Int) * 1 * 1216984096232612480231209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082F01LogP0 * (q11EdgeS005G008082F01LogY ^ 2)) = N3.frac (13383844295913580329) (1216984096232612480231209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1216984096232612480231209 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1216984096232612480231209 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13383844295913580329 : Int) * 1216984096232612480231209 = (13383844295913580329 : Int) * 1216984096232612480231209 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082F01LogP0 * (q11EdgeS005G008082F01LogY ^ 2)) = q11EdgeS005G008082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F01LogY ^ 2) 0 q11EdgeS005G008082F01LogP0 q11EdgeS005G008082F01LogP1 q11EdgeS005G008082F01LogP0_exact hBridge19
theorem q11EdgeS005G008082F01LogP2_exact : (q11EdgeS005G008082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G008082F01LogP2 := by
  have hBridge1 : q11EdgeS005G008082F01LogP2 = N3.frac (179127288137258480774456375127535748241) (1481050290483108593999100077663442597830097601681) := by simp only [q11EdgeS005G008082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082F01LogP1 = N3.frac (13383844295913580329) (1216984096232612480231209) := by simp only [q11EdgeS005G008082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082F01LogY = N3.frac (3658393677) (1103170021453) := by simp only [q11EdgeS005G008082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1103170021453 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1103170021453 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1216984096232612480231209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3658393677 : Int) * (3658393677 : Int) * (1216984096232612480231209 : Int) = (13383844295913580329 : Int) * 1103170021453 * 1103170021453 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogY) = N3.frac (13383844295913580329) (1216984096232612480231209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F01LogY ^ 2) = (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogY) := pow_two q11EdgeS005G008082F01LogY
  have hBridge10 : (q11EdgeS005G008082F01LogY ^ 2) = N3.frac (13383844295913580329) (1216984096232612480231209) := hBridge9.trans hBridge8
  have hInt11 : (1216984096232612480231209 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1216984096232612480231209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1481050290483108593999100077663442597830097601681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13383844295913580329 : Int) * (13383844295913580329 : Int) * (1481050290483108593999100077663442597830097601681 : Int) = (179127288137258480774456375127535748241 : Int) * 1216984096232612480231209 * 1216984096232612480231209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082F01LogP1 * (q11EdgeS005G008082F01LogY ^ 2)) = N3.frac (179127288137258480774456375127535748241) (1481050290483108593999100077663442597830097601681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1481050290483108593999100077663442597830097601681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1481050290483108593999100077663442597830097601681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (179127288137258480774456375127535748241 : Int) * 1481050290483108593999100077663442597830097601681 = (179127288137258480774456375127535748241 : Int) * 1481050290483108593999100077663442597830097601681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082F01LogP1 * (q11EdgeS005G008082F01LogY ^ 2)) = q11EdgeS005G008082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F01LogY ^ 2) 1 q11EdgeS005G008082F01LogP1 q11EdgeS005G008082F01LogP2 q11EdgeS005G008082F01LogP1_exact hBridge19
theorem q11EdgeS005G008082F01LogP3_exact : (q11EdgeS005G008082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G008082F01LogP3 := by
  have hBridge1 : q11EdgeS005G008082F01LogP3 = N3.frac (2397411733578315261682889538001017251489025660932273951289) (1802414649238634096954254277600527323911576809248908386746768615267062329) := by simp only [q11EdgeS005G008082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082F01LogP2 = N3.frac (179127288137258480774456375127535748241) (1481050290483108593999100077663442597830097601681) := by simp only [q11EdgeS005G008082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082F01LogY = N3.frac (3658393677) (1103170021453) := by simp only [q11EdgeS005G008082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1103170021453 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1103170021453 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1216984096232612480231209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3658393677 : Int) * (3658393677 : Int) * (1216984096232612480231209 : Int) = (13383844295913580329 : Int) * 1103170021453 * 1103170021453 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogY) = N3.frac (13383844295913580329) (1216984096232612480231209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F01LogY ^ 2) = (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogY) := pow_two q11EdgeS005G008082F01LogY
  have hBridge10 : (q11EdgeS005G008082F01LogY ^ 2) = N3.frac (13383844295913580329) (1216984096232612480231209) := hBridge9.trans hBridge8
  have hInt11 : (1481050290483108593999100077663442597830097601681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1216984096232612480231209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1802414649238634096954254277600527323911576809248908386746768615267062329 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (179127288137258480774456375127535748241 : Int) * (13383844295913580329 : Int) * (1802414649238634096954254277600527323911576809248908386746768615267062329 : Int) = (2397411733578315261682889538001017251489025660932273951289 : Int) * 1481050290483108593999100077663442597830097601681 * 1216984096232612480231209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082F01LogP2 * (q11EdgeS005G008082F01LogY ^ 2)) = N3.frac (2397411733578315261682889538001017251489025660932273951289) (1802414649238634096954254277600527323911576809248908386746768615267062329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1802414649238634096954254277600527323911576809248908386746768615267062329 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1802414649238634096954254277600527323911576809248908386746768615267062329 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2397411733578315261682889538001017251489025660932273951289 : Int) * 1802414649238634096954254277600527323911576809248908386746768615267062329 = (2397411733578315261682889538001017251489025660932273951289 : Int) * 1802414649238634096954254277600527323911576809248908386746768615267062329 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082F01LogP2 * (q11EdgeS005G008082F01LogY ^ 2)) = q11EdgeS005G008082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F01LogY ^ 2) 2 q11EdgeS005G008082F01LogP2 q11EdgeS005G008082F01LogP3 q11EdgeS005G008082F01LogP2_exact hBridge19
theorem q11EdgeS005G008082F01LogP4_exact : (q11EdgeS005G008082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G008082F01LogP4 := by
  have hBridge1 : q11EdgeS005G008082F01LogP4 = N3.frac (32086585355408422851096910846324075763335603690127038907540339829391734594081) (2193509962940100346721112773120715679399792774530922716375981863795553485808490439430548134025761) := by simp only [q11EdgeS005G008082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082F01LogP3 = N3.frac (2397411733578315261682889538001017251489025660932273951289) (1802414649238634096954254277600527323911576809248908386746768615267062329) := by simp only [q11EdgeS005G008082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082F01LogY = N3.frac (3658393677) (1103170021453) := by simp only [q11EdgeS005G008082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1103170021453 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1103170021453 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1216984096232612480231209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3658393677 : Int) * (3658393677 : Int) * (1216984096232612480231209 : Int) = (13383844295913580329 : Int) * 1103170021453 * 1103170021453 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogY) = N3.frac (13383844295913580329) (1216984096232612480231209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F01LogY ^ 2) = (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogY) := pow_two q11EdgeS005G008082F01LogY
  have hBridge10 : (q11EdgeS005G008082F01LogY ^ 2) = N3.frac (13383844295913580329) (1216984096232612480231209) := hBridge9.trans hBridge8
  have hInt11 : (1802414649238634096954254277600527323911576809248908386746768615267062329 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1216984096232612480231209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2193509962940100346721112773120715679399792774530922716375981863795553485808490439430548134025761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2397411733578315261682889538001017251489025660932273951289 : Int) * (13383844295913580329 : Int) * (2193509962940100346721112773120715679399792774530922716375981863795553485808490439430548134025761 : Int) = (32086585355408422851096910846324075763335603690127038907540339829391734594081 : Int) * 1802414649238634096954254277600527323911576809248908386746768615267062329 * 1216984096232612480231209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082F01LogP3 * (q11EdgeS005G008082F01LogY ^ 2)) = N3.frac (32086585355408422851096910846324075763335603690127038907540339829391734594081) (2193509962940100346721112773120715679399792774530922716375981863795553485808490439430548134025761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2193509962940100346721112773120715679399792774530922716375981863795553485808490439430548134025761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2193509962940100346721112773120715679399792774530922716375981863795553485808490439430548134025761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (32086585355408422851096910846324075763335603690127038907540339829391734594081 : Int) * 2193509962940100346721112773120715679399792774530922716375981863795553485808490439430548134025761 = (32086585355408422851096910846324075763335603690127038907540339829391734594081 : Int) * 2193509962940100346721112773120715679399792774530922716375981863795553485808490439430548134025761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082F01LogP3 * (q11EdgeS005G008082F01LogY ^ 2)) = q11EdgeS005G008082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F01LogY ^ 2) 3 q11EdgeS005G008082F01LogP3 q11EdgeS005G008082F01LogP4 q11EdgeS005G008082F01LogP3_exact hBridge19
theorem q11EdgeS005G008082F01LogP5_exact : (q11EdgeS005G008082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G008082F01LogP5 := by
  have hBridge1 : q11EdgeS005G008082F01LogP5 = N3.frac (429441862384327240776081633600374336948135407194976784464566683964912344609252637378236201432649) (2669466739825889315495044070431442841547711409020385066322754141974700651849374866607892267744352446522458253617242175049) := by simp only [q11EdgeS005G008082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082F01LogP4 = N3.frac (32086585355408422851096910846324075763335603690127038907540339829391734594081) (2193509962940100346721112773120715679399792774530922716375981863795553485808490439430548134025761) := by simp only [q11EdgeS005G008082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082F01LogY = N3.frac (3658393677) (1103170021453) := by simp only [q11EdgeS005G008082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1103170021453 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1103170021453 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1216984096232612480231209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3658393677 : Int) * (3658393677 : Int) * (1216984096232612480231209 : Int) = (13383844295913580329 : Int) * 1103170021453 * 1103170021453 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogY) = N3.frac (13383844295913580329) (1216984096232612480231209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F01LogY ^ 2) = (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogY) := pow_two q11EdgeS005G008082F01LogY
  have hBridge10 : (q11EdgeS005G008082F01LogY ^ 2) = N3.frac (13383844295913580329) (1216984096232612480231209) := hBridge9.trans hBridge8
  have hInt11 : (2193509962940100346721112773120715679399792774530922716375981863795553485808490439430548134025761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1216984096232612480231209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2669466739825889315495044070431442841547711409020385066322754141974700651849374866607892267744352446522458253617242175049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (32086585355408422851096910846324075763335603690127038907540339829391734594081 : Int) * (13383844295913580329 : Int) * (2669466739825889315495044070431442841547711409020385066322754141974700651849374866607892267744352446522458253617242175049 : Int) = (429441862384327240776081633600374336948135407194976784464566683964912344609252637378236201432649 : Int) * 2193509962940100346721112773120715679399792774530922716375981863795553485808490439430548134025761 * 1216984096232612480231209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082F01LogP4 * (q11EdgeS005G008082F01LogY ^ 2)) = N3.frac (429441862384327240776081633600374336948135407194976784464566683964912344609252637378236201432649) (2669466739825889315495044070431442841547711409020385066322754141974700651849374866607892267744352446522458253617242175049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2669466739825889315495044070431442841547711409020385066322754141974700651849374866607892267744352446522458253617242175049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2669466739825889315495044070431442841547711409020385066322754141974700651849374866607892267744352446522458253617242175049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (429441862384327240776081633600374336948135407194976784464566683964912344609252637378236201432649 : Int) * 2669466739825889315495044070431442841547711409020385066322754141974700651849374866607892267744352446522458253617242175049 = (429441862384327240776081633600374336948135407194976784464566683964912344609252637378236201432649 : Int) * 2669466739825889315495044070431442841547711409020385066322754141974700651849374866607892267744352446522458253617242175049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082F01LogP4 * (q11EdgeS005G008082F01LogY ^ 2)) = q11EdgeS005G008082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F01LogY ^ 2) 4 q11EdgeS005G008082F01LogP4 q11EdgeS005G008082F01LogP5 q11EdgeS005G008082F01LogP4_exact hBridge19
theorem q11EdgeS005G008082F01LogP6_exact : (q11EdgeS005G008082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G008082F01LogP6 := by
  have hBridge1 : q11EdgeS005G008082F01LogP6 = N3.frac (5747583020298982876797497949388525253583197221746226390655271300729360983552723559232692742606956871732004744761521) (3248698567790028385259414617865378468175259043806603222638627941701831259855947078500054595111023842742904193388678573293467744163330957570904241) := by simp only [q11EdgeS005G008082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082F01LogP5 = N3.frac (429441862384327240776081633600374336948135407194976784464566683964912344609252637378236201432649) (2669466739825889315495044070431442841547711409020385066322754141974700651849374866607892267744352446522458253617242175049) := by simp only [q11EdgeS005G008082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082F01LogY = N3.frac (3658393677) (1103170021453) := by simp only [q11EdgeS005G008082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1103170021453 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1103170021453 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1216984096232612480231209 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3658393677 : Int) * (3658393677 : Int) * (1216984096232612480231209 : Int) = (13383844295913580329 : Int) * 1103170021453 * 1103170021453 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogY) = N3.frac (13383844295913580329) (1216984096232612480231209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F01LogY ^ 2) = (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogY) := pow_two q11EdgeS005G008082F01LogY
  have hBridge10 : (q11EdgeS005G008082F01LogY ^ 2) = N3.frac (13383844295913580329) (1216984096232612480231209) := hBridge9.trans hBridge8
  have hInt11 : (2669466739825889315495044070431442841547711409020385066322754141974700651849374866607892267744352446522458253617242175049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1216984096232612480231209 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3248698567790028385259414617865378468175259043806603222638627941701831259855947078500054595111023842742904193388678573293467744163330957570904241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (429441862384327240776081633600374336948135407194976784464566683964912344609252637378236201432649 : Int) * (13383844295913580329 : Int) * (3248698567790028385259414617865378468175259043806603222638627941701831259855947078500054595111023842742904193388678573293467744163330957570904241 : Int) = (5747583020298982876797497949388525253583197221746226390655271300729360983552723559232692742606956871732004744761521 : Int) * 2669466739825889315495044070431442841547711409020385066322754141974700651849374866607892267744352446522458253617242175049 * 1216984096232612480231209 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082F01LogP5 * (q11EdgeS005G008082F01LogY ^ 2)) = N3.frac (5747583020298982876797497949388525253583197221746226390655271300729360983552723559232692742606956871732004744761521) (3248698567790028385259414617865378468175259043806603222638627941701831259855947078500054595111023842742904193388678573293467744163330957570904241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3248698567790028385259414617865378468175259043806603222638627941701831259855947078500054595111023842742904193388678573293467744163330957570904241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3248698567790028385259414617865378468175259043806603222638627941701831259855947078500054595111023842742904193388678573293467744163330957570904241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5747583020298982876797497949388525253583197221746226390655271300729360983552723559232692742606956871732004744761521 : Int) * 3248698567790028385259414617865378468175259043806603222638627941701831259855947078500054595111023842742904193388678573293467744163330957570904241 = (5747583020298982876797497949388525253583197221746226390655271300729360983552723559232692742606956871732004744761521 : Int) * 3248698567790028385259414617865378468175259043806603222638627941701831259855947078500054595111023842742904193388678573293467744163330957570904241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082F01LogP5 * (q11EdgeS005G008082F01LogY ^ 2)) = q11EdgeS005G008082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F01LogY ^ 2) 5 q11EdgeS005G008082F01LogP5 q11EdgeS005G008082F01LogP6 q11EdgeS005G008082F01LogP5_exact hBridge19
def q11EdgeS005G008082F01LogPositive : QI := ⟨((573415676027 : Rat) / 274877906944), ((1146831352055 : Rat) / 549755813888)⟩
theorem q11EdgeS005G008082F01LogPositive_exact : logPos q11EdgeS005G008082F01LogArgument q11EdgeS005G008082F01LogK = q11EdgeS005G008082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G008082F01LogArgument q11EdgeS005G008082F01LogK q11EdgeS005G008082F01LogDown q11EdgeS005G008082F01LogUp q11EdgeS005G008082F01LogY q11EdgeS005G008082F01LogH0 q11EdgeS005G008082F01LogP6 q11EdgeS005G008082F01LogPositive
    q11EdgeS005G008082F01LogDown_exact q11EdgeS005G008082F01LogUp_exact q11EdgeS005G008082F01LogY_exact q11EdgeS005G008082F01LogH0_exact q11EdgeS005G008082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082F01LogDown = N3.frac (553414207565) (549755813888) := by simp only [q11EdgeS005G008082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G008082F01LogUp = N3.frac (1106828415131) (1099511627776) := by simp only [q11EdgeS005G008082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G008082F01LogY = N3.frac (3658393677) (1103170021453) := by simp only [q11EdgeS005G008082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G008082F01LogH0 = N3.frac (1027748462415956304436553232062287293783948743864840519405052512910336064283615739588960776504618773637128359510559719285868) (1027744694832967386465591967116105493995868892472848250534260344660259750962009323644038523081575691911146427642638237393865) := by simp only [q11EdgeS005G008082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G008082F01LogP6 = N3.frac (5747583020298982876797497949388525253583197221746226390655271300729360983552723559232692742606956871732004744761521) (3248698567790028385259414617865378468175259043806603222638627941701831259855947078500054595111023842742904193388678573293467744163330957570904241) := by simp only [q11EdgeS005G008082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (553414207565 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G008082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1103170021453 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1103170021453 ≤ (3658393677 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G008082F01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1103170021453 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1027744694832967386465591967116105493995868892472848250534260344660259750962009323644038523081575691911146427642638237393865 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1133777137047091569978896432209818568353233848802647354761893503130345923465312262952379997643460291714662723152353536563308158860585845 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3658393677 : Int) * (1027748462415956304436553232062287293783948743864840519405052512910336064283615739588960776504618773637128359510559719285868 : Int) * (1133777137047091569978896432209818568353233848802647354761893503130345923465312262952379997643460291714662723152353536563308158860585845 : Int) = (3759908476449006688058973391850585505736639488647225098804839915084134325520245356409932683765507482769564682870814491766314446656636 : Int) * 1103170021453 * 1027744694832967386465591967116105493995868892472848250534260344660259750962009323644038523081575691911146427642638237393865 := by decide +kernel
  have hBridge21 : (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogH0) = N3.frac (3759908476449006688058973391850585505736639488647225098804839915084134325520245356409932683765507482769564682870814491766314446656636) (1133777137047091569978896432209818568353233848802647354761893503130345923465312262952379997643460291714662723152353536563308158860585845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1133777137047091569978896432209818568353233848802647354761893503130345923465312262952379997643460291714662723152353536563308158860585845 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1133777137047091569978896432209818568353233848802647354761893503130345923465312262952379997643460291714662723152353536563308158860585845 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (3759908476449006688058973391850585505736639488647225098804839915084134325520245356409932683765507482769564682870814491766314446656636 : Int) * (1133777137047091569978896432209818568353233848802647354761893503130345923465312262952379997643460291714662723152353536563308158860585845 : Int) = (7519816952898013376117946783701171011473278977294450197609679830168268651040490712819865367531014965539129365741628983532628893313272 : Int) * 1 * 1133777137047091569978896432209818568353233848802647354761893503130345923465312262952379997643460291714662723152353536563308158860585845 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogH0)) = N3.frac (7519816952898013376117946783701171011473278977294450197609679830168268651040490712819865367531014965539129365741628983532628893313272) (1133777137047091569978896432209818568353233848802647354761893503130345923465312262952379997643460291714662723152353536563308158860585845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1103170021453 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3248698567790028385259414617865378468175259043806603222638627941701831259855947078500054595111023842742904193388678573293467744163330957570904241 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3583866868723255988566107372960771361802864797119962743901314121713694424264671156278537902750299401515484117384112202467476244193425327999433464312578682173 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3658393677 : Int) * (5747583020298982876797497949388525253583197221746226390655271300729360983552723559232692742606956871732004744761521 : Int) * (3583866868723255988566107372960771361802864797119962743901314121713694424264671156278537902750299401515484117384112202467476244193425327999433464312578682173 : Int) = (21026921379494361606007236507463446804063590309480361526183776413307859710479784865225818101237079515756066196769547299302717 : Int) * 1103170021453 * 3248698567790028385259414617865378468175259043806603222638627941701831259855947078500054595111023842742904193388678573293467744163330957570904241 := by decide +kernel
  have hBridge31 : (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogP6) = N3.frac (21026921379494361606007236507463446804063590309480361526183776413307859710479784865225818101237079515756066196769547299302717) (3583866868723255988566107372960771361802864797119962743901314121713694424264671156278537902750299401515484117384112202467476244193425327999433464312578682173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1103170021453 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1103170021453 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1216984096232612480231209 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3658393677 : Int) * (3658393677 : Int) * (1216984096232612480231209 : Int) = (13383844295913580329 : Int) * 1103170021453 * 1103170021453 := by decide +kernel
  have hBridge36 : (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogY) = N3.frac (13383844295913580329) (1216984096232612480231209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G008082F01LogY ^ 2) = (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogY) := pow_two q11EdgeS005G008082F01LogY
  have hBridge38 : (q11EdgeS005G008082F01LogY ^ 2) = N3.frac (13383844295913580329) (1216984096232612480231209) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1216984096232612480231209 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1216984096232612480231209 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1216984096232612480231209 - (13383844295913580329 : Int) * 1) * (1216984096232612480231209 : Int) = (1216970712388316566650880 : Int) * 1 * 1216984096232612480231209 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G008082F01LogY ^ 2)) = N3.frac (1216970712388316566650880) (1216984096232612480231209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3583866868723255988566107372960771361802864797119962743901314121713694424264671156278537902750299401515484117384112202467476244193425327999433464312578682173 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1216984096232612480231209 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3583827454965675456238457812424954162630878733045581433094177161016884806095028557550954650803064574738084365550000215691266120897660779879539798747497103360 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1216970712388316566650880 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (21026921379494361606007236507463446804063590309480361526183776413307859710479784865225818101237079515756066196769547299302717 : Int) * 1216984096232612480231209 * (3583827454965675456238457812424954162630878733045581433094177161016884806095028557550954650803064574738084365550000215691266120897660779879539798747497103360 : Int) = (21026921379494361606007236507463446804063590309480361526183776413307859710479784865225818101237079515756066196769547299302717 : Int) * 3583866868723255988566107372960771361802864797119962743901314121713694424264671156278537902750299401515484117384112202467476244193425327999433464312578682173 * (1216970712388316566650880 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogP6) / ((1 : Rat) - (q11EdgeS005G008082F01LogY ^ 2))) = N3.frac (21026921379494361606007236507463446804063590309480361526183776413307859710479784865225818101237079515756066196769547299302717) (3583827454965675456238457812424954162630878733045581433094177161016884806095028557550954650803064574738084365550000215691266120897660779879539798747497103360) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (3583827454965675456238457812424954162630878733045581433094177161016884806095028557550954650803064574738084365550000215691266120897660779879539798747497103360 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1791913727482837728119228906212477081315439366522790716547088580508442403047514278775477325401532287369042182775000107845633060448830389939769899373748551680 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (21026921379494361606007236507463446804063590309480361526183776413307859710479784865225818101237079515756066196769547299302717 : Int) * (1791913727482837728119228906212477081315439366522790716547088580508442403047514278775477325401532287369042182775000107845633060448830389939769899373748551680 : Int) = (21026921379494361606007236507463446804063590309480361526183776413307859710479784865225818101237079515756066196769547299302717 : Int) * 1 * 3583827454965675456238457812424954162630878733045581433094177161016884806095028557550954650803064574738084365550000215691266120897660779879539798747497103360 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogP6) / ((1 : Rat) - (q11EdgeS005G008082F01LogY ^ 2)))) = N3.frac (21026921379494361606007236507463446804063590309480361526183776413307859710479784865225818101237079515756066196769547299302717) (1791913727482837728119228906212477081315439366522790716547088580508442403047514278775477325401532287369042182775000107845633060448830389939769899373748551680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS005G008082F01LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G008082F01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G008082F01LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G008082F01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1106828415131 : Int) * 549755813888 - (553414207565 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G008082F01LogUp - q11EdgeS005G008082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1106828415130 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (553414207565 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1106828415130 : Int) = (1 : Int) * 1099511627776 * (553414207565 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G008082F01LogUp - q11EdgeS005G008082F01LogDown) / q11EdgeS005G008082F01LogDown) = N3.frac (1) (1106828415130) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1133777137047091569978896432209818568353233848802647354761893503130345923465312262952379997643460291714662723152353536563308158860585845 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (1791913727482837728119228906212477081315439366522790716547088580508442403047514278775477325401532287369042182775000107845633060448830389939769899373748551680 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (137977357016178505065180625778360735261288831222254885174125820699150065034658599465711754055917986127416248073675008304113745654559940025362282251778638479360 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((7519816952898013376117946783701171011473278977294450197609679830168268651040490712819865367531014965539129365741628983532628893313272 : Int) * 1791913727482837728119228906212477081315439366522790716547088580508442403047514278775477325401532287369042182775000107845633060448830389939769899373748551680 - (21026921379494361606007236507463446804063590309480361526183776413307859710479784865225818101237079515756066196769547299302717 : Int) * 1133777137047091569978896432209818568353233848802647354761893503130345923465312262952379997643460291714662723152353536563308158860585845) * (137977357016178505065180625778360735261288831222254885174125820699150065034658599465711754055917986127416248073675008304113745654559940025362282251778638479360 : Int) = (915139699419803530271222025406117980386941852746550179969354659930801204015631933783203595637645080397990589407182482689624304000546496752365908792323138727 : Int) * 1133777137047091569978896432209818568353233848802647354761893503130345923465312262952379997643460291714662723152353536563308158860585845 * 1791913727482837728119228906212477081315439366522790716547088580508442403047514278775477325401532287369042182775000107845633060448830389939769899373748551680 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogP6) / ((1 : Rat) - (q11EdgeS005G008082F01LogY ^ 2))))) = N3.frac (915139699419803530271222025406117980386941852746550179969354659930801204015631933783203595637645080397990589407182482689624304000546496752365908792323138727) (137977357016178505065180625778360735261288831222254885174125820699150065034658599465711754055917986127416248073675008304113745654559940025362282251778638479360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G008082F01LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (137977357016178505065180625778360735261288831222254885174125820699150065034658599465711754055917986127416248073675008304113745654559940025362282251778638479360 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (13158546163194513803976118638835977102402575609422195928013403005518919471231327005931067853538321125737786109321118193065046849685663225685337281396736000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((915139699419803530271222025406117980386941852746550179969354659930801204015631933783203595637645080397990589407182482689624304000546496752365908792323138727 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 137977357016178505065180625778360735261288831222254885174125820699150065034658599465711754055917986127416248073675008304113745654559940025362282251778638479360) * (13158546163194513803976118638835977102402575609422195928013403005518919471231327005931067853538321125737786109321118193065046849685663225685337281396736000000000000000000000 : Int) = (27449702042584529935722357707310244155028091100800544901068890126622424594155330914044263607610750702649638566115073113747620402767946571246677743508234097130875423445573111 : Int) * 137977357016178505065180625778360735261288831222254885174125820699150065034658599465711754055917986127416248073675008304113745654559940025362282251778638479360 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogP6) / ((1 : Rat) - (q11EdgeS005G008082F01LogY ^ 2))))) + ((q11EdgeS005G008082F01LogK : Rat) * L2.lo)) = N3.frac (27449702042584529935722357707310244155028091100800544901068890126622424594155330914044263607610750702649638566115073113747620402767946571246677743508234097130875423445573111) (13158546163194513803976118638835977102402575609422195928013403005518919471231327005931067853538321125737786109321118193065046849685663225685337281396736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1133777137047091569978896432209818568353233848802647354761893503130345923465312262952379997643460291714662723152353536563308158860585845 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1791913727482837728119228906212477081315439366522790716547088580508442403047514278775477325401532287369042182775000107845633060448830389939769899373748551680 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (27595471403235701013036125155672147052257766244450977034825164139830013006931719893142350811183597225483249614735001660822749130911988005072456450355727695872 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((7519816952898013376117946783701171011473278977294450197609679830168268651040490712819865367531014965539129365741628983532628893313272 : Int) * 1791913727482837728119228906212477081315439366522790716547088580508442403047514278775477325401532287369042182775000107845633060448830389939769899373748551680 + (21026921379494361606007236507463446804063590309480361526183776413307859710479784865225818101237079515756066196769547299302717 : Int) * 1133777137047091569978896432209818568353233848802647354761893503130345923465312262952379997643460291714662723152353536563308158860585845) * (27595471403235701013036125155672147052257766244450977034825164139830013006931719893142350811183597225483249614735001660822749130911988005072456450355727695872 : Int) = (183027939883960706054244405081871225255876796886775058878300806147725399384658381891647179441058898158680895255285451735442962849194586189333683815283151429 : Int) * 1133777137047091569978896432209818568353233848802647354761893503130345923465312262952379997643460291714662723152353536563308158860585845 * 1791913727482837728119228906212477081315439366522790716547088580508442403047514278775477325401532287369042182775000107845633060448830389939769899373748551680 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogP6) / ((1 : Rat) - (q11EdgeS005G008082F01LogY ^ 2))))) = N3.frac (183027939883960706054244405081871225255876796886775058878300806147725399384658381891647179441058898158680895255285451735442962849194586189333683815283151429) (27595471403235701013036125155672147052257766244450977034825164139830013006931719893142350811183597225483249614735001660822749130911988005072456450355727695872) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (27595471403235701013036125155672147052257766244450977034825164139830013006931719893142350811183597225483249614735001660822749130911988005072456450355727695872 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1106828415130 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (137977357016178505065180625778360735261288831222254885174125820699150065034658599465711754055917986127416248073675008304113745654559940025362282251778638479360 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((183027939883960706054244405081871225255876796886775058878300806147725399384658381891647179441058898158680895255285451735442962849194586189333683815283151429 : Int) * 1106828415130 + (1 : Int) * 27595471403235701013036125155672147052257766244450977034825164139830013006931719893142350811183597225483249614735001660822749130911988005072456450355727695872) * (137977357016178505065180625778360735261288831222254885174125820699150065034658599465711754055917986127416248073675008304113745654559940025362282251778638479360 : Int) = (915139699544463644820208094016758509294097629519844701276562056899862003975572469239367037296385037871630883218868120363222122149188259609098853064909200217 : Int) * 27595471403235701013036125155672147052257766244450977034825164139830013006931719893142350811183597225483249614735001660822749130911988005072456450355727695872 * 1106828415130 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogP6) / ((1 : Rat) - (q11EdgeS005G008082F01LogY ^ 2))))) + ((q11EdgeS005G008082F01LogUp - q11EdgeS005G008082F01LogDown) / q11EdgeS005G008082F01LogDown)) = N3.frac (915139699544463644820208094016758509294097629519844701276562056899862003975572469239367037296385037871630883218868120363222122149188259609098853064909200217) (137977357016178505065180625778360735261288831222254885174125820699150065034658599465711754055917986127416248073675008304113745654559940025362282251778638479360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G008082F01LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (137977357016178505065180625778360735261288831222254885174125820699150065034658599465711754055917986127416248073675008304113745654559940025362282251778638479360 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (13158546163194513803976118638835977102402575609422195928013403005518919471231327005931067853538321125737786109321118193065046849685663225685337281396736000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((915139699544463644820208094016758509294097629519844701276562056899862003975572469239367037296385037871630883218868120363222122149188259609098853064909200217 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 137977357016178505065180625778360735261288831222254885174125820699150065034658599465711754055917986127416248073675008304113745654559940025362282251778638479360) * (13158546163194513803976118638835977102402575609422195928013403005518919471231327005931067853538321125737786109321118193065046849685663225685337281396736000000000000000000000 : Int) = (27449702042596418450714396256700958423150067729495878069774932787396257435597660129814375992098161796921372379971144547392472713174599669140304355335728325643266213121794569 : Int) * 137977357016178505065180625778360735261288831222254885174125820699150065034658599465711754055917986127416248073675008304113745654559940025362282251778638479360 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogP6) / ((1 : Rat) - (q11EdgeS005G008082F01LogY ^ 2))))) + ((q11EdgeS005G008082F01LogUp - q11EdgeS005G008082F01LogDown) / q11EdgeS005G008082F01LogDown)) + ((q11EdgeS005G008082F01LogK : Rat) * L2.hi)) = N3.frac (27449702042596418450714396256700958423150067729495878069774932787396257435597660129814375992098161796921372379971144547392472713174599669140304355335728325643266213121794569) (13158546163194513803976118638835977102402575609422195928013403005518919471231327005931067853538321125737786109321118193065046849685663225685337281396736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (13158546163194513803976118638835977102402575609422195928013403005518919471231327005931067853538321125737786109321118193065046849685663225685337281396736000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (2293662704108 : Int) * 13158546163194513803976118638835977102402575609422195928013403005518919471231327005931067853538321125737786109321118193065046849685663225685337281396736000000000000000000000 ≤ (27449702042584529935722357707310244155028091100800544901068890126622424594155330914044263607610750702649638566115073113747620402767946571246677743508234097130875423445573111 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (27449702042584529935722357707310244155028091100800544901068890126622424594155330914044263607610750702649638566115073113747620402767946571246677743508234097130875423445573111 : Int) * 1099511627776 < ((2293662704108 : Int)+1) * 13158546163194513803976118638835977102402575609422195928013403005518919471231327005931067853538321125737786109321118193065046849685663225685337281396736000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogP6) / ((1 : Rat) - (q11EdgeS005G008082F01LogY ^ 2))))) + ((q11EdgeS005G008082F01LogK : Rat) * L2.lo))) = N3.frac (2293662704108) 1099511627776 := root129_rdn_cert (2293662704108 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (13158546163194513803976118638835977102402575609422195928013403005518919471231327005931067853538321125737786109321118193065046849685663225685337281396736000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((2293662704110 : Int)-1) * 13158546163194513803976118638835977102402575609422195928013403005518919471231327005931067853538321125737786109321118193065046849685663225685337281396736000000000000000000000 < (27449702042596418450714396256700958423150067729495878069774932787396257435597660129814375992098161796921372379971144547392472713174599669140304355335728325643266213121794569 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (27449702042596418450714396256700958423150067729495878069774932787396257435597660129814375992098161796921372379971144547392472713174599669140304355335728325643266213121794569 : Int) * 1099511627776 ≤ (2293662704110 : Int) * 13158546163194513803976118638835977102402575609422195928013403005518919471231327005931067853538321125737786109321118193065046849685663225685337281396736000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogP6) / ((1 : Rat) - (q11EdgeS005G008082F01LogY ^ 2))))) + ((q11EdgeS005G008082F01LogUp - q11EdgeS005G008082F01LogDown) / q11EdgeS005G008082F01LogDown)) + ((q11EdgeS005G008082F01LogK : Rat) * L2.hi))) = N3.frac (2293662704110) 1099511627776 := root129_rup_cert (2293662704110 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G008082F01LogPositive.lo = N3.frac (573415676027) (274877906944) := by simp only [q11EdgeS005G008082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G008082F01LogPositive.hi = N3.frac (1146831352055) (549755813888) := by simp only [q11EdgeS005G008082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (2293662704108 : Int) * 274877906944 = (573415676027 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogP6) / ((1 : Rat) - (q11EdgeS005G008082F01LogY ^ 2))))) + ((q11EdgeS005G008082F01LogK : Rat) * L2.lo))) = q11EdgeS005G008082F01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (2293662704110 : Int) * 549755813888 = (1146831352055 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082F01LogY * q11EdgeS005G008082F01LogP6) / ((1 : Rat) - (q11EdgeS005G008082F01LogY ^ 2))))) + ((q11EdgeS005G008082F01LogUp - q11EdgeS005G008082F01LogDown) / q11EdgeS005G008082F01LogDown)) + ((q11EdgeS005G008082F01LogK : Rat) * L2.hi))) = q11EdgeS005G008082F01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G008082F01LogValue : QI := ⟨((573415676027 : Rat) / 274877906944), ((1146831352055 : Rat) / 549755813888)⟩
theorem q11EdgeS005G008082F01LogValue_exact : logI q11EdgeS005G008082F01LogArgument = q11EdgeS005G008082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G008082F01LogArgument q11EdgeS005G008082F01LogK q11EdgeS005G008082F01LogPositive q11EdgeS005G008082F01LogValue q11EdgeS005G008082F01LogK_exact q11EdgeS005G008082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082F01LogArgument = N3.frac (52897194746677685943694506906496445990059481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (6568439143957869066222210014274762025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 6568439143957869066222210014274762025000000 < (52897194746677685943694506906496445990059481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G008082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082F01LogPositive.lo = N3.frac (573415676027) (274877906944) := by simp only [q11EdgeS005G008082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G008082F01LogPositive.hi = N3.frac (1146831352055) (549755813888) := by simp only [q11EdgeS005G008082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G008082F01LogValue.lo = N3.frac (573415676027) (274877906944) := by simp only [q11EdgeS005G008082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G008082F01LogValue.hi = N3.frac (1146831352055) (549755813888) := by simp only [q11EdgeS005G008082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (573415676027 : Int) * 274877906944 = (573415676027 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G008082F01LogPositive.lo = q11EdgeS005G008082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1146831352055 : Int) * 549755813888 = (1146831352055 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G008082F01LogPositive.hi = q11EdgeS005G008082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G008082F01AtanMagnitude : Rat := ((6655147873252373507941 : Rat) / 2933632821575000000000)
def q11EdgeS005G008082F01AtanReduced : Rat := ((2933632821575000000000 : Rat) / 6655147873252373507941)
def q11EdgeS005G008082F01AtanRatio : Rat := ((-787882230102373507941 : Rat) / 16243928568079747015882)
def q11EdgeS005G008082F01AtanDown : Rat := ((-53329813025 : Rat) / 1099511627776)
def q11EdgeS005G008082F01AtanUp : Rat := ((-1666556657 : Rat) / 34359738368)
def q11EdgeS005G008082F01AtanIndex : Nat := 2
theorem q11EdgeS005G008082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G008082F01AtanArgument = q11EdgeS005G008082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G008082F01AtanArgument = N3.frac (6655147873252373507941) (2933632821575000000000) := by simp only [q11EdgeS005G008082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 2933632821575000000000 ≤ (6655147873252373507941 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G008082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G008082F01AtanMagnitude = N3.frac (6655147873252373507941) (2933632821575000000000) := by simp only [q11EdgeS005G008082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (6655147873252373507941 : Int) * 2933632821575000000000 = (6655147873252373507941 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G008082F01AtanArgument = q11EdgeS005G008082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G008082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G008082F01AtanMagnitude = q11EdgeS005G008082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G008082F01AtanMagnitude = N3.frac (6655147873252373507941) (2933632821575000000000) := by simp only [q11EdgeS005G008082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 2933632821575000000000 < (6655147873252373507941 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G008082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (6655147873252373507941 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (6655147873252373507941 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 2933632821575000000000 * (6655147873252373507941 : Int) = (2933632821575000000000 : Int) * 1 * (6655147873252373507941 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G008082F01AtanMagnitude) = N3.frac (2933632821575000000000) (6655147873252373507941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G008082F01AtanReduced = N3.frac (2933632821575000000000) (6655147873252373507941) := by simp only [q11EdgeS005G008082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (6655147873252373507941 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (6655147873252373507941 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2933632821575000000000 : Int) * 6655147873252373507941 = (2933632821575000000000 : Int) * 6655147873252373507941 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G008082F01AtanMagnitude) = q11EdgeS005G008082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G008082F01AtanIndex_exact : atIdx q11EdgeS005G008082F01AtanReduced = q11EdgeS005G008082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G008082F01AtanReduced = N3.frac (2933632821575000000000) (6655147873252373507941) := by simp only [q11EdgeS005G008082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (6655147873252373507941 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 6655147873252373507941 ≤ (2933632821575000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G008082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (6655147873252373507941 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 6655147873252373507941 ≤ (2933632821575000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G008082F01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (6655147873252373507941 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (2933632821575000000000 : Int) * 8 < (5 : Int) * 6655147873252373507941 := by decide +kernel
  have hBridge37 : q11EdgeS005G008082F01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G008082F01AtanIndex]
theorem q11EdgeS005G008082F01AtanRatio_exact : (q11EdgeS005G008082F01AtanReduced - (q11EdgeS005G008082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G008082F01AtanReduced * ((q11EdgeS005G008082F01AtanIndex : Rat) / 4)) = q11EdgeS005G008082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G008082F01AtanReduced = N3.frac (2933632821575000000000) (6655147873252373507941) := by simp only [q11EdgeS005G008082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G008082F01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G008082F01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G008082F01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G008082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6655147873252373507941 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13310295746504747015882 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((2933632821575000000000 : Int) * 2 - (1 : Int) * 6655147873252373507941) * (13310295746504747015882 : Int) = (-787882230102373507941 : Int) * 6655147873252373507941 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G008082F01AtanReduced - ((q11EdgeS005G008082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-787882230102373507941) (13310295746504747015882) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6655147873252373507941 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6655147873252373507941 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2933632821575000000000 : Int) * (1 : Int) * (6655147873252373507941 : Int) = (1466816410787500000000 : Int) * 6655147873252373507941 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082F01AtanReduced * ((q11EdgeS005G008082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1466816410787500000000) (6655147873252373507941) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6655147873252373507941 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6655147873252373507941 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 6655147873252373507941 + (1466816410787500000000 : Int) * 1) * (6655147873252373507941 : Int) = (8121964284039873507941 : Int) * 1 * 6655147873252373507941 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G008082F01AtanReduced * ((q11EdgeS005G008082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8121964284039873507941) (6655147873252373507941) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (13310295746504747015882 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (6655147873252373507941 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16243928568079747015882 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8121964284039873507941 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-787882230102373507941 : Int) * 6655147873252373507941 * (16243928568079747015882 : Int) = (-787882230102373507941 : Int) * 13310295746504747015882 * (8121964284039873507941 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G008082F01AtanReduced - ((q11EdgeS005G008082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G008082F01AtanReduced * ((q11EdgeS005G008082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-787882230102373507941) (16243928568079747015882) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G008082F01AtanRatio = N3.frac (-787882230102373507941) (16243928568079747015882) := by simp only [q11EdgeS005G008082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (16243928568079747015882 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (16243928568079747015882 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-787882230102373507941 : Int) * 16243928568079747015882 = (-787882230102373507941 : Int) * 16243928568079747015882 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G008082F01AtanReduced - ((q11EdgeS005G008082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G008082F01AtanReduced * ((q11EdgeS005G008082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G008082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G008082F01AtanDown_exact : rdn q11EdgeS005G008082F01AtanRatio = q11EdgeS005G008082F01AtanDown := by
  have hBridge1 : q11EdgeS005G008082F01AtanRatio = N3.frac (-787882230102373507941) (16243928568079747015882) := by simp only [q11EdgeS005G008082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (16243928568079747015882 : Nat) := by decide +kernel
  have hInt3 : (-53329813025 : Int) * 16243928568079747015882 ≤ (-787882230102373507941 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-787882230102373507941 : Int) * 1099511627776 < ((-53329813025 : Int)+1) * 16243928568079747015882 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G008082F01AtanRatio) = N3.frac (-53329813025) 1099511627776 := root129_rdn_cert (-53329813025 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G008082F01AtanDown = N3.frac (-53329813025) (1099511627776) := by simp only [q11EdgeS005G008082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-53329813025 : Int) * 1099511627776 = (-53329813025 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G008082F01AtanRatio) = q11EdgeS005G008082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G008082F01AtanUp_exact : rup q11EdgeS005G008082F01AtanRatio = q11EdgeS005G008082F01AtanUp := by
  have hBridge1 : q11EdgeS005G008082F01AtanRatio = N3.frac (-787882230102373507941) (16243928568079747015882) := by simp only [q11EdgeS005G008082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (16243928568079747015882 : Nat) := by decide +kernel
  have hInt3 : ((-53329813024 : Int)-1) * 16243928568079747015882 < (-787882230102373507941 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-787882230102373507941 : Int) * 1099511627776 ≤ (-53329813024 : Int) * 16243928568079747015882 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G008082F01AtanRatio) = N3.frac (-53329813024) 1099511627776 := root129_rup_cert (-53329813024 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G008082F01AtanUp = N3.frac (-1666556657) (34359738368) := by simp only [q11EdgeS005G008082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-53329813024 : Int) * 34359738368 = (-1666556657 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G008082F01AtanRatio) = q11EdgeS005G008082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G008082F01AtanH0 : Rat := ((1788097842388511079949522558079017952484473167947081402476747633203660152034035329382331074992508505709832709471825027240193 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G008082F01AtanH1 : Rat := ((492717703672011398877327400592364167001623177269342805747297220465972867030323615728727341284122431 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G008082F01AtanH2 : Rat := ((1222371250772068602286254964986011047454079960196655988119626314704008757893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G008082F01AtanH3 : Rat := ((144424425019206021588181333964467260625035072343999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G008082F01AtanH4 : Rat := ((13272587395145387784912311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G008082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G008082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G008082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G008082F01AtanP1 : Rat := ((2844068957281459650625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G008082F01AtanP2 : Rat := ((8088728233772049159060475831179947062890625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G008082F01AtanP3 : Rat := ((23004900873557174650239908879307146703160717630655315215087890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G008082F01AtanP4 : Rat := ((65427524439821093949908817124164746932305915598326609737829770563411712548980712890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G008082F01AtanP5 : Rat := ((186080391211069196106806873704073608222306661897171155432341304421281941739265157546025338478183746337890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G008082F01AtanP6 : Rat := ((529225464202191657324745542464896826445139389445572769670131610817269175013497405704920139988359888827024125852644443511962890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G008082F01AtanH6_exact : hsum (-q11EdgeS005G008082F01AtanDown ^ 2) 6 0 = q11EdgeS005G008082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G008082F01AtanDown = N3.frac (-53329813025) (1099511627776) := by simp only [q11EdgeS005G008082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53329813025 : Int) * (-53329813025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2844068957281459650625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082F01AtanDown * q11EdgeS005G008082F01AtanDown) = N3.frac (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F01AtanDown ^ 2) = (q11EdgeS005G008082F01AtanDown * q11EdgeS005G008082F01AtanDown) := pow_two q11EdgeS005G008082F01AtanDown
  have hBridge8 : (q11EdgeS005G008082F01AtanDown ^ 2) = N3.frac (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082F01AtanDown ^ 2)) = N3.frac (-2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G008082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G008082F01AtanH5_exact : hsum (-q11EdgeS005G008082F01AtanDown ^ 2) 5 1 = q11EdgeS005G008082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G008082F01AtanDown = N3.frac (-53329813025) (1099511627776) := by simp only [q11EdgeS005G008082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53329813025 : Int) * (-53329813025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2844068957281459650625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082F01AtanDown * q11EdgeS005G008082F01AtanDown) = N3.frac (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F01AtanDown ^ 2) = (q11EdgeS005G008082F01AtanDown * q11EdgeS005G008082F01AtanDown) := pow_two q11EdgeS005G008082F01AtanDown
  have hBridge8 : (q11EdgeS005G008082F01AtanDown ^ 2) = N3.frac (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082F01AtanDown ^ 2)) = N3.frac (-2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2844068957281459650625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G008082F01AtanDown ^ 2)) * q11EdgeS005G008082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G008082F01AtanDown ^ 2)) * q11EdgeS005G008082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G008082F01AtanDown ^ 2)) * q11EdgeS005G008082F01AtanH6)) = q11EdgeS005G008082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082F01AtanDown ^ 2) 5 0 q11EdgeS005G008082F01AtanH6 q11EdgeS005G008082F01AtanH5 q11EdgeS005G008082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_47b1128ceb4ca04d : q11EdgeS005G008082F01AtanH4 = N3.frac (13272587395145387784912311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G008082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F01AtanH4_exact : hsum (-q11EdgeS005G008082F01AtanDown ^ 2) 4 2 = q11EdgeS005G008082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G008082F01AtanDown = N3.frac (-53329813025) (1099511627776) := by simp only [q11EdgeS005G008082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53329813025 : Int) * (-53329813025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2844068957281459650625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082F01AtanDown * q11EdgeS005G008082F01AtanDown) = N3.frac (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F01AtanDown ^ 2) = (q11EdgeS005G008082F01AtanDown * q11EdgeS005G008082F01AtanDown) := pow_two q11EdgeS005G008082F01AtanDown
  have hBridge8 : (q11EdgeS005G008082F01AtanDown ^ 2) = N3.frac (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082F01AtanDown ^ 2)) = N3.frac (-2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082F01AtanH4 = N3.frac (13272587395145387784912311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_47b1128ceb4ca04d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2844068957281459650625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2844068957281459650625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G008082F01AtanDown ^ 2)) * q11EdgeS005G008082F01AtanH5) = N3.frac (-2844068957281459650625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2844068957281459650625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13272587395145387784912311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G008082F01AtanDown ^ 2)) * q11EdgeS005G008082F01AtanH5)) = N3.frac (13272587395145387784912311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13272587395145387784912311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13272587395145387784912311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G008082F01AtanDown ^ 2)) * q11EdgeS005G008082F01AtanH5)) = q11EdgeS005G008082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082F01AtanDown ^ 2) 4 1 q11EdgeS005G008082F01AtanH5 q11EdgeS005G008082F01AtanH4 q11EdgeS005G008082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9ebddb84d495ccc4 : q11EdgeS005G008082F01AtanH3 = N3.frac (144424425019206021588181333964467260625035072343999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G008082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F01AtanH3_exact : hsum (-q11EdgeS005G008082F01AtanDown ^ 2) 3 3 = q11EdgeS005G008082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G008082F01AtanDown = N3.frac (-53329813025) (1099511627776) := by simp only [q11EdgeS005G008082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53329813025 : Int) * (-53329813025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2844068957281459650625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082F01AtanDown * q11EdgeS005G008082F01AtanDown) = N3.frac (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F01AtanDown ^ 2) = (q11EdgeS005G008082F01AtanDown * q11EdgeS005G008082F01AtanDown) := pow_two q11EdgeS005G008082F01AtanDown
  have hBridge8 : (q11EdgeS005G008082F01AtanDown ^ 2) = N3.frac (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082F01AtanDown ^ 2)) = N3.frac (-2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082F01AtanH3 = N3.frac (144424425019206021588181333964467260625035072343999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9ebddb84d495ccc4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082F01AtanH4 = N3.frac (13272587395145387784912311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_47b1128ceb4ca04d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2844068957281459650625 : Int) * (13272587395145387784912311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-37748153793338187711923496349251188700321344375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082F01AtanDown ^ 2)) * q11EdgeS005G008082F01AtanH4) = N3.frac (-37748153793338187711923496349251188700321344375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-37748153793338187711923496349251188700321344375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144424425019206021588181333964467260625035072343999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G008082F01AtanDown ^ 2)) * q11EdgeS005G008082F01AtanH4)) = N3.frac (144424425019206021588181333964467260625035072343999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144424425019206021588181333964467260625035072343999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144424425019206021588181333964467260625035072343999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G008082F01AtanDown ^ 2)) * q11EdgeS005G008082F01AtanH4)) = q11EdgeS005G008082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082F01AtanDown ^ 2) 3 2 q11EdgeS005G008082F01AtanH4 q11EdgeS005G008082F01AtanH3 q11EdgeS005G008082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7835909ed5969223 : q11EdgeS005G008082F01AtanH2 = N3.frac (1222371250772068602286254964986011047454079960196655988119626314704008757893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G008082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F01AtanH2_exact : hsum (-q11EdgeS005G008082F01AtanDown ^ 2) 2 4 = q11EdgeS005G008082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G008082F01AtanDown = N3.frac (-53329813025) (1099511627776) := by simp only [q11EdgeS005G008082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53329813025 : Int) * (-53329813025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2844068957281459650625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082F01AtanDown * q11EdgeS005G008082F01AtanDown) = N3.frac (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F01AtanDown ^ 2) = (q11EdgeS005G008082F01AtanDown * q11EdgeS005G008082F01AtanDown) := pow_two q11EdgeS005G008082F01AtanDown
  have hBridge8 : (q11EdgeS005G008082F01AtanDown ^ 2) = N3.frac (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082F01AtanDown ^ 2)) = N3.frac (-2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082F01AtanH2 = N3.frac (1222371250772068602286254964986011047454079960196655988119626314704008757893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7835909ed5969223
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082F01AtanH3 = N3.frac (144424425019206021588181333964467260625035072343999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9ebddb84d495ccc4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2844068957281459650625 : Int) * (144424425019206021588181333964467260625035072343999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-410753023870347622994040605766296802873276067629589971729356558355349375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082F01AtanDown ^ 2)) * q11EdgeS005G008082F01AtanH3) = N3.frac (-410753023870347622994040605766296802873276067629589971729356558355349375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-410753023870347622994040605766296802873276067629589971729356558355349375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222371250772068602286254964986011047454079960196655988119626314704008757893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G008082F01AtanDown ^ 2)) * q11EdgeS005G008082F01AtanH3)) = N3.frac (1222371250772068602286254964986011047454079960196655988119626314704008757893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222371250772068602286254964986011047454079960196655988119626314704008757893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222371250772068602286254964986011047454079960196655988119626314704008757893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G008082F01AtanDown ^ 2)) * q11EdgeS005G008082F01AtanH3)) = q11EdgeS005G008082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082F01AtanDown ^ 2) 2 3 q11EdgeS005G008082F01AtanH3 q11EdgeS005G008082F01AtanH2 q11EdgeS005G008082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bafcb74fd2a5d931 : q11EdgeS005G008082F01AtanH1 = N3.frac (492717703672011398877327400592364167001623177269342805747297220465972867030323615728727341284122431) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G008082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F01AtanH1_exact : hsum (-q11EdgeS005G008082F01AtanDown ^ 2) 1 5 = q11EdgeS005G008082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G008082F01AtanDown = N3.frac (-53329813025) (1099511627776) := by simp only [q11EdgeS005G008082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53329813025 : Int) * (-53329813025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2844068957281459650625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082F01AtanDown * q11EdgeS005G008082F01AtanDown) = N3.frac (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F01AtanDown ^ 2) = (q11EdgeS005G008082F01AtanDown * q11EdgeS005G008082F01AtanDown) := pow_two q11EdgeS005G008082F01AtanDown
  have hBridge8 : (q11EdgeS005G008082F01AtanDown ^ 2) = N3.frac (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082F01AtanDown ^ 2)) = N3.frac (-2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082F01AtanH1 = N3.frac (492717703672011398877327400592364167001623177269342805747297220465972867030323615728727341284122431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bafcb74fd2a5d931
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082F01AtanH2 = N3.frac (1222371250772068602286254964986011047454079960196655988119626314704008757893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7835909ed5969223
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2844068957281459650625 : Int) * (1222371250772068602286254964986011047454079960196655988119626314704008757893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-695301625718830155922613532802371471601567395043984110469390940959889625004351326576900798226625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082F01AtanDown ^ 2)) * q11EdgeS005G008082F01AtanH2) = N3.frac (-695301625718830155922613532802371471601567395043984110469390940959889625004351326576900798226625) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-695301625718830155922613532802371471601567395043984110469390940959889625004351326576900798226625 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492717703672011398877327400592364167001623177269342805747297220465972867030323615728727341284122431 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G008082F01AtanDown ^ 2)) * q11EdgeS005G008082F01AtanH2)) = N3.frac (492717703672011398877327400592364167001623177269342805747297220465972867030323615728727341284122431) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492717703672011398877327400592364167001623177269342805747297220465972867030323615728727341284122431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492717703672011398877327400592364167001623177269342805747297220465972867030323615728727341284122431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G008082F01AtanDown ^ 2)) * q11EdgeS005G008082F01AtanH2)) = q11EdgeS005G008082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082F01AtanDown ^ 2) 1 4 q11EdgeS005G008082F01AtanH2 q11EdgeS005G008082F01AtanH1 q11EdgeS005G008082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2f18bed385027b13 : q11EdgeS005G008082F01AtanH0 = N3.frac (1788097842388511079949522558079017952484473167947081402476747633203660152034035329382331074992508505709832709471825027240193) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G008082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F01AtanH0_exact : hsum (-q11EdgeS005G008082F01AtanDown ^ 2) 0 6 = q11EdgeS005G008082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G008082F01AtanDown = N3.frac (-53329813025) (1099511627776) := by simp only [q11EdgeS005G008082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53329813025 : Int) * (-53329813025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2844068957281459650625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082F01AtanDown * q11EdgeS005G008082F01AtanDown) = N3.frac (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F01AtanDown ^ 2) = (q11EdgeS005G008082F01AtanDown * q11EdgeS005G008082F01AtanDown) := pow_two q11EdgeS005G008082F01AtanDown
  have hBridge8 : (q11EdgeS005G008082F01AtanDown ^ 2) = N3.frac (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082F01AtanDown ^ 2)) = N3.frac (-2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082F01AtanH0 = N3.frac (1788097842388511079949522558079017952484473167947081402476747633203660152034035329382331074992508505709832709471825027240193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2f18bed385027b13
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082F01AtanH1 = N3.frac (492717703672011398877327400592364167001623177269342805747297220465972867030323615728727341284122431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bafcb74fd2a5d931
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2844068957281459650625 : Int) * (492717703672011398877327400592364167001623177269342805747297220465972867030323615728727341284122431 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-1401323125716572682029428119069276426012946483570491914899300879008650023635618496013154830627011475248188705288985669375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082F01AtanDown ^ 2)) * q11EdgeS005G008082F01AtanH1) = N3.frac (-1401323125716572682029428119069276426012946483570491914899300879008650023635618496013154830627011475248188705288985669375) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-1401323125716572682029428119069276426012946483570491914899300879008650023635618496013154830627011475248188705288985669375 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1788097842388511079949522558079017952484473167947081402476747633203660152034035329382331074992508505709832709471825027240193 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G008082F01AtanDown ^ 2)) * q11EdgeS005G008082F01AtanH1)) = N3.frac (1788097842388511079949522558079017952484473167947081402476747633203660152034035329382331074992508505709832709471825027240193) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1788097842388511079949522558079017952484473167947081402476747633203660152034035329382331074992508505709832709471825027240193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1788097842388511079949522558079017952484473167947081402476747633203660152034035329382331074992508505709832709471825027240193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G008082F01AtanDown ^ 2)) * q11EdgeS005G008082F01AtanH1)) = q11EdgeS005G008082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082F01AtanDown ^ 2) 0 5 q11EdgeS005G008082F01AtanH1 q11EdgeS005G008082F01AtanH0 q11EdgeS005G008082F01AtanH1_exact hBridge33
theorem q11EdgeS005G008082F01AtanP0_exact : (q11EdgeS005G008082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G008082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G008082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G008082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2bceccb569162c8b : q11EdgeS005G008082F01AtanP1 = N3.frac (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G008082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F01AtanP1_exact : (q11EdgeS005G008082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G008082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G008082F01AtanP1 = N3.frac (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2bceccb569162c8b
  have hBridge2 : q11EdgeS005G008082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082F01AtanDown = N3.frac (-53329813025) (1099511627776) := by simp only [q11EdgeS005G008082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53329813025 : Int) * (-53329813025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2844068957281459650625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082F01AtanDown * q11EdgeS005G008082F01AtanDown) = N3.frac (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F01AtanDown ^ 2) = (q11EdgeS005G008082F01AtanDown * q11EdgeS005G008082F01AtanDown) := pow_two q11EdgeS005G008082F01AtanDown
  have hBridge10 : (q11EdgeS005G008082F01AtanDown ^ 2) = N3.frac (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2844068957281459650625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2844068957281459650625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082F01AtanP0 * (q11EdgeS005G008082F01AtanDown ^ 2)) = N3.frac (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2844068957281459650625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2844068957281459650625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082F01AtanP0 * (q11EdgeS005G008082F01AtanDown ^ 2)) = q11EdgeS005G008082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F01AtanDown ^ 2) 0 q11EdgeS005G008082F01AtanP0 q11EdgeS005G008082F01AtanP1 q11EdgeS005G008082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f5dfa11aa3fa902f : q11EdgeS005G008082F01AtanP2 = N3.frac (8088728233772049159060475831179947062890625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G008082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F01AtanP2_exact : (q11EdgeS005G008082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G008082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G008082F01AtanP2 = N3.frac (8088728233772049159060475831179947062890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f5dfa11aa3fa902f
  have hBridge2 : q11EdgeS005G008082F01AtanP1 = N3.frac (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2bceccb569162c8b
  have hBridge3 : q11EdgeS005G008082F01AtanDown = N3.frac (-53329813025) (1099511627776) := by simp only [q11EdgeS005G008082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53329813025 : Int) * (-53329813025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2844068957281459650625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082F01AtanDown * q11EdgeS005G008082F01AtanDown) = N3.frac (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F01AtanDown ^ 2) = (q11EdgeS005G008082F01AtanDown * q11EdgeS005G008082F01AtanDown) := pow_two q11EdgeS005G008082F01AtanDown
  have hBridge10 : (q11EdgeS005G008082F01AtanDown ^ 2) = N3.frac (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2844068957281459650625 : Int) * (2844068957281459650625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (8088728233772049159060475831179947062890625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082F01AtanP1 * (q11EdgeS005G008082F01AtanDown ^ 2)) = N3.frac (8088728233772049159060475831179947062890625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8088728233772049159060475831179947062890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (8088728233772049159060475831179947062890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082F01AtanP1 * (q11EdgeS005G008082F01AtanDown ^ 2)) = q11EdgeS005G008082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F01AtanDown ^ 2) 1 q11EdgeS005G008082F01AtanP1 q11EdgeS005G008082F01AtanP2 q11EdgeS005G008082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_373642c2e8ad3817 : q11EdgeS005G008082F01AtanP3 = N3.frac (23004900873557174650239908879307146703160717630655315215087890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G008082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F01AtanP3_exact : (q11EdgeS005G008082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G008082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G008082F01AtanP3 = N3.frac (23004900873557174650239908879307146703160717630655315215087890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_373642c2e8ad3817
  have hBridge2 : q11EdgeS005G008082F01AtanP2 = N3.frac (8088728233772049159060475831179947062890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f5dfa11aa3fa902f
  have hBridge3 : q11EdgeS005G008082F01AtanDown = N3.frac (-53329813025) (1099511627776) := by simp only [q11EdgeS005G008082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53329813025 : Int) * (-53329813025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2844068957281459650625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082F01AtanDown * q11EdgeS005G008082F01AtanDown) = N3.frac (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F01AtanDown ^ 2) = (q11EdgeS005G008082F01AtanDown * q11EdgeS005G008082F01AtanDown) := pow_two q11EdgeS005G008082F01AtanDown
  have hBridge10 : (q11EdgeS005G008082F01AtanDown ^ 2) = N3.frac (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8088728233772049159060475831179947062890625 : Int) * (2844068957281459650625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (23004900873557174650239908879307146703160717630655315215087890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082F01AtanP2 * (q11EdgeS005G008082F01AtanDown ^ 2)) = N3.frac (23004900873557174650239908879307146703160717630655315215087890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23004900873557174650239908879307146703160717630655315215087890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (23004900873557174650239908879307146703160717630655315215087890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082F01AtanP2 * (q11EdgeS005G008082F01AtanDown ^ 2)) = q11EdgeS005G008082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F01AtanDown ^ 2) 2 q11EdgeS005G008082F01AtanP2 q11EdgeS005G008082F01AtanP3 q11EdgeS005G008082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a6aef497d478d132 : q11EdgeS005G008082F01AtanP4 = N3.frac (65427524439821093949908817124164746932305915598326609737829770563411712548980712890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G008082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F01AtanP4_exact : (q11EdgeS005G008082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G008082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G008082F01AtanP4 = N3.frac (65427524439821093949908817124164746932305915598326609737829770563411712548980712890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a6aef497d478d132
  have hBridge2 : q11EdgeS005G008082F01AtanP3 = N3.frac (23004900873557174650239908879307146703160717630655315215087890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_373642c2e8ad3817
  have hBridge3 : q11EdgeS005G008082F01AtanDown = N3.frac (-53329813025) (1099511627776) := by simp only [q11EdgeS005G008082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53329813025 : Int) * (-53329813025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2844068957281459650625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082F01AtanDown * q11EdgeS005G008082F01AtanDown) = N3.frac (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F01AtanDown ^ 2) = (q11EdgeS005G008082F01AtanDown * q11EdgeS005G008082F01AtanDown) := pow_two q11EdgeS005G008082F01AtanDown
  have hBridge10 : (q11EdgeS005G008082F01AtanDown ^ 2) = N3.frac (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23004900873557174650239908879307146703160717630655315215087890625 : Int) * (2844068957281459650625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (65427524439821093949908817124164746932305915598326609737829770563411712548980712890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082F01AtanP3 * (q11EdgeS005G008082F01AtanDown ^ 2)) = N3.frac (65427524439821093949908817124164746932305915598326609737829770563411712548980712890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65427524439821093949908817124164746932305915598326609737829770563411712548980712890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (65427524439821093949908817124164746932305915598326609737829770563411712548980712890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082F01AtanP3 * (q11EdgeS005G008082F01AtanDown ^ 2)) = q11EdgeS005G008082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F01AtanDown ^ 2) 3 q11EdgeS005G008082F01AtanP3 q11EdgeS005G008082F01AtanP4 q11EdgeS005G008082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c8cb7d1dc1b0e13a : q11EdgeS005G008082F01AtanP5 = N3.frac (186080391211069196106806873704073608222306661897171155432341304421281941739265157546025338478183746337890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G008082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F01AtanP5_exact : (q11EdgeS005G008082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G008082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G008082F01AtanP5 = N3.frac (186080391211069196106806873704073608222306661897171155432341304421281941739265157546025338478183746337890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c8cb7d1dc1b0e13a
  have hBridge2 : q11EdgeS005G008082F01AtanP4 = N3.frac (65427524439821093949908817124164746932305915598326609737829770563411712548980712890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a6aef497d478d132
  have hBridge3 : q11EdgeS005G008082F01AtanDown = N3.frac (-53329813025) (1099511627776) := by simp only [q11EdgeS005G008082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53329813025 : Int) * (-53329813025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2844068957281459650625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082F01AtanDown * q11EdgeS005G008082F01AtanDown) = N3.frac (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F01AtanDown ^ 2) = (q11EdgeS005G008082F01AtanDown * q11EdgeS005G008082F01AtanDown) := pow_two q11EdgeS005G008082F01AtanDown
  have hBridge10 : (q11EdgeS005G008082F01AtanDown ^ 2) = N3.frac (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65427524439821093949908817124164746932305915598326609737829770563411712548980712890625 : Int) * (2844068957281459650625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (186080391211069196106806873704073608222306661897171155432341304421281941739265157546025338478183746337890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082F01AtanP4 * (q11EdgeS005G008082F01AtanDown ^ 2)) = N3.frac (186080391211069196106806873704073608222306661897171155432341304421281941739265157546025338478183746337890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (186080391211069196106806873704073608222306661897171155432341304421281941739265157546025338478183746337890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (186080391211069196106806873704073608222306661897171155432341304421281941739265157546025338478183746337890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082F01AtanP4 * (q11EdgeS005G008082F01AtanDown ^ 2)) = q11EdgeS005G008082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F01AtanDown ^ 2) 4 q11EdgeS005G008082F01AtanP4 q11EdgeS005G008082F01AtanP5 q11EdgeS005G008082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_13b037712ec8bd0d : q11EdgeS005G008082F01AtanP6 = N3.frac (529225464202191657324745542464896826445139389445572769670131610817269175013497405704920139988359888827024125852644443511962890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G008082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F01AtanP6_exact : (q11EdgeS005G008082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G008082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G008082F01AtanP6 = N3.frac (529225464202191657324745542464896826445139389445572769670131610817269175013497405704920139988359888827024125852644443511962890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_13b037712ec8bd0d
  have hBridge2 : q11EdgeS005G008082F01AtanP5 = N3.frac (186080391211069196106806873704073608222306661897171155432341304421281941739265157546025338478183746337890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c8cb7d1dc1b0e13a
  have hBridge3 : q11EdgeS005G008082F01AtanDown = N3.frac (-53329813025) (1099511627776) := by simp only [q11EdgeS005G008082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53329813025 : Int) * (-53329813025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2844068957281459650625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082F01AtanDown * q11EdgeS005G008082F01AtanDown) = N3.frac (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F01AtanDown ^ 2) = (q11EdgeS005G008082F01AtanDown * q11EdgeS005G008082F01AtanDown) := pow_two q11EdgeS005G008082F01AtanDown
  have hBridge10 : (q11EdgeS005G008082F01AtanDown ^ 2) = N3.frac (2844068957281459650625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (186080391211069196106806873704073608222306661897171155432341304421281941739265157546025338478183746337890625 : Int) * (2844068957281459650625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (529225464202191657324745542464896826445139389445572769670131610817269175013497405704920139988359888827024125852644443511962890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082F01AtanP5 * (q11EdgeS005G008082F01AtanDown ^ 2)) = N3.frac (529225464202191657324745542464896826445139389445572769670131610817269175013497405704920139988359888827024125852644443511962890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (529225464202191657324745542464896826445139389445572769670131610817269175013497405704920139988359888827024125852644443511962890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (529225464202191657324745542464896826445139389445572769670131610817269175013497405704920139988359888827024125852644443511962890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082F01AtanP5 * (q11EdgeS005G008082F01AtanDown ^ 2)) = q11EdgeS005G008082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F01AtanDown ^ 2) 5 q11EdgeS005G008082F01AtanP5 q11EdgeS005G008082F01AtanP6 q11EdgeS005G008082F01AtanP5_exact hBridge19
def q11EdgeS005G008082F01AtanSeries : QI := ⟨((-1498664243397432304861326220453301681123627603602767704659038121220613192689543677864261217674963142189602376201182053165640878015347582868714197979703424384725 : Rat) / (9009 * 2 ^ 520)), ((-1498664243369308433053765301635992205524258609652047086985838940078177897972518215279766842435074866880683665076426025431961412094245224278576233248470364782891 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G008082F01AtanShifted : QI := ⟨((6121859628902113719455463704734809976626805139231733216463649827539901770288458293682720903112595111312098653132662552290106844266285571757956014641953597248060356225618663463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1224371925783104845316119005125940706173263799424199155024868537481011475686800356936426273528469856250199803890284069694221195776223621702051844858606343612656785191507907781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G008082F01AtanPositive : QI := ⟨((3407902669908994540678474720447138985212622763362186156552687927853511955150139973585294916011507614047135561309286549187824647315722797379368909537116645216040198754921294651 : Rat) / (859165191650390625 * 2 ^ 520)), ((17039513349558383210591229863096929335569999739646992943329931819614720310617380788763830218016816522836936623519600718499553216536709495348452852997216050660468155269159069657 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G008082F01AtanValue : QI := ⟨((635305470171 : Rat) / 549755813888), ((158826367543 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_3fd07106d0af3cc4 : q11EdgeS005G008082F01AtanSeries.lo = N3.frac (-1498664243397432304861326220453301681123627603602767704659038121220613192689543677864261217674963142189602376201182053165640878015347582868714197979703424384725) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1a41645dc1b0c8c7 : q11EdgeS005G008082F01AtanSeries.hi = N3.frac (-1498664243369308433053765301635992205524258609652047086985838940078177897972518215279766842435074866880683665076426025431961412094245224278576233248470364782891) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F01AtanSeries_exact : atser q11EdgeS005G008082F01AtanRatio = q11EdgeS005G008082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G008082F01AtanRatio q11EdgeS005G008082F01AtanDown q11EdgeS005G008082F01AtanUp q11EdgeS005G008082F01AtanH0 q11EdgeS005G008082F01AtanP6 q11EdgeS005G008082F01AtanSeries
    q11EdgeS005G008082F01AtanDown_exact q11EdgeS005G008082F01AtanUp_exact q11EdgeS005G008082F01AtanH0_exact q11EdgeS005G008082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082F01AtanDown = N3.frac (-53329813025) (1099511627776) := by simp only [q11EdgeS005G008082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G008082F01AtanUp = N3.frac (-1666556657) (34359738368) := by simp only [q11EdgeS005G008082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G008082F01AtanH0 = N3.frac (1788097842388511079949522558079017952484473167947081402476747633203660152034035329382331074992508505709832709471825027240193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2f18bed385027b13
  have hBridge7 : q11EdgeS005G008082F01AtanP6 = N3.frac (529225464202191657324745542464896826445139389445572769670131610817269175013497405704920139988359888827024125852644443511962890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_13b037712ec8bd0d
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-53329813025 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G008082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-53329813025 : Int) * (1788097842388511079949522558079017952484473167947081402476747633203660152034035329382331074992508505709832709471825027240193 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-95358923604985215301848864460373730581615288262247274288539723188862477653618177552204004967997731885227523300161575208235024454913825 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G008082F01AtanDown * q11EdgeS005G008082F01AtanH0) = N3.frac (-95358923604985215301848864460373730581615288262247274288539723188862477653618177552204004967997731885227523300161575208235024454913825) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G008082F01AtanDown) = N3.frac (53329813025) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-53329813025) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (53329813025 : Int) * (529225464202191657324745542464896826445139389445572769670131610817269175013497405704920139988359888827024125852644443511962890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (28223495053971711880343551485355145380235159059195054220539509732027032544565818497565959388136058547554983198885596874298155307769775390625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G008082F01AtanDown) * q11EdgeS005G008082F01AtanP6) = N3.frac (28223495053971711880343551485355145380235159059195054220539509732027032544565818497565959388136058547554983198885596874298155307769775390625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (28223495053971711880343551485355145380235159059195054220539509732027032544565818497565959388136058547554983198885596874298155307769775390625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (28223495053971711880343551485355145380235159059195054220539509732027032544565818497565959388136058547554983198885596874298155307769775390625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G008082F01AtanDown) * q11EdgeS005G008082F01AtanP6) / (13 : Rat)) = N3.frac (28223495053971711880343551485355145380235159059195054220539509732027032544565818497565959388136058547554983198885596874298155307769775390625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-95358923604985215301848864460373730581615288262247274288539723188862477653618177552204004967997731885227523300161575208235024454913825 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (28223495053971711880343551485355145380235159059195054220539509732027032544565818497565959388136058547554983198885596874298155307769775390625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1498664243397432304861326220453301681123627603602767704659038121220613192689543677864261217674963142189602376201182053165640878015347582868714197979703424384725 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G008082F01AtanDown * q11EdgeS005G008082F01AtanH0) - (((-q11EdgeS005G008082F01AtanDown) * q11EdgeS005G008082F01AtanP6) / (13 : Rat))) = N3.frac (-1498664243397432304861326220453301681123627603602767704659038121220613192689543677864261217674963142189602376201182053165640878015347582868714197979703424384725) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-95358923604985215301848864460373730581615288262247274288539723188862477653618177552204004967997731885227523300161575208235024454913825 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (28223495053971711880343551485355145380235159059195054220539509732027032544565818497565959388136058547554983198885596874298155307769775390625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1498664243397432265743562075648509014967465244900536207653107665176268043021783189274794110906738704563182664244604906254434164359910315091470941410794732978475 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G008082F01AtanDown * q11EdgeS005G008082F01AtanH0) + (((-q11EdgeS005G008082F01AtanDown) * q11EdgeS005G008082F01AtanP6) / (13 : Rat))) = N3.frac (-1498664243397432265743562075648509014967465244900536207653107665176268043021783189274794110906738704563182664244604906254434164359910315091470941410794732978475) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-1666556657 : Int) * 1099511627776 - (-53329813025 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G008082F01AtanUp - q11EdgeS005G008082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-1498664243397432265743562075648509014967465244900536207653107665176268043021783189274794110906738704563182664244604906254434164359910315091470941410794732978475 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1498664243369308433053765301635992205524258609652047086985838940078177897972518215279766842435074866880683665076426025431961412094245224278576233248470364782891 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G008082F01AtanDown * q11EdgeS005G008082F01AtanH0) + (((-q11EdgeS005G008082F01AtanDown) * q11EdgeS005G008082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G008082F01AtanUp - q11EdgeS005G008082F01AtanDown)) = N3.frac (-1498664243369308433053765301635992205524258609652047086985838940078177897972518215279766842435074866880683665076426025431961412094245224278576233248470364782891) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G008082F01AtanSeries.lo = N3.frac (-1498664243397432304861326220453301681123627603602767704659038121220613192689543677864261217674963142189602376201182053165640878015347582868714197979703424384725) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3fd07106d0af3cc4
  have hBridge53 : q11EdgeS005G008082F01AtanSeries.hi = N3.frac (-1498664243369308433053765301635992205524258609652047086985838940078177897972518215279766842435074866880683665076426025431961412094245224278576233248470364782891) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a41645dc1b0c8c7
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-1498664243397432304861326220453301681123627603602767704659038121220613192689543677864261217674963142189602376201182053165640878015347582868714197979703424384725 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-1498664243397432304861326220453301681123627603602767704659038121220613192689543677864261217674963142189602376201182053165640878015347582868714197979703424384725 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G008082F01AtanDown * q11EdgeS005G008082F01AtanH0) - (((-q11EdgeS005G008082F01AtanDown) * q11EdgeS005G008082F01AtanP6) / (13 : Rat))) = q11EdgeS005G008082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-1498664243369308433053765301635992205524258609652047086985838940078177897972518215279766842435074866880683665076426025431961412094245224278576233248470364782891 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-1498664243369308433053765301635992205524258609652047086985838940078177897972518215279766842435074866880683665076426025431961412094245224278576233248470364782891 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G008082F01AtanDown * q11EdgeS005G008082F01AtanH0) + (((-q11EdgeS005G008082F01AtanDown) * q11EdgeS005G008082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G008082F01AtanUp - q11EdgeS005G008082F01AtanDown)) = q11EdgeS005G008082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_292da379678ce7f2 : q11EdgeS005G008082F01AtanShifted.lo = N3.frac (6121859628902113719455463704734809976626805139231733216463649827539901770288458293682720903112595111312098653132662552290106844266285571757956014641953597248060356225618663463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c03cadce133480ea : q11EdgeS005G008082F01AtanShifted.hi = N3.frac (1224371925783104845316119005125940706173263799424199155024868537481011475686800356936426273528469856250199803890284069694221195776223621702051844858606343612656785191507907781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F01AtanShifted_exact : atanS q11EdgeS005G008082F01AtanReduced = q11EdgeS005G008082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G008082F01AtanReduced q11EdgeS005G008082F01AtanRatio q11EdgeS005G008082F01AtanIndex q11EdgeS005G008082F01AtanSeries q11EdgeS005G008082F01AtanShifted
    q11EdgeS005G008082F01AtanIndex_exact q11EdgeS005G008082F01AtanRatio_exact q11EdgeS005G008082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G008082F01AtanSeries.lo = N3.frac (-1498664243397432304861326220453301681123627603602767704659038121220613192689543677864261217674963142189602376201182053165640878015347582868714197979703424384725) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3fd07106d0af3cc4
  have hBridge9 : q11EdgeS005G008082F01AtanSeries.hi = N3.frac (-1498664243369308433053765301635992205524258609652047086985838940078177897972518215279766842435074866880683665076426025431961412094245224278576233248470364782891) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a41645dc1b0c8c7
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-1498664243397432304861326220453301681123627603602767704659038121220613192689543677864261217674963142189602376201182053165640878015347582868714197979703424384725 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6121859628902113719455463704734809976626805139231733216463649827539901770288458293682720903112595111312098653132662552290106844266285571757956014641953597248060356225618663463 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G008082F01AtanSeries.lo) = N3.frac (6121859628902113719455463704734809976626805139231733216463649827539901770288458293682720903112595111312098653132662552290106844266285571757956014641953597248060356225618663463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-1498664243369308433053765301635992205524258609652047086985838940078177897972518215279766842435074866880683665076426025431961412094245224278576233248470364782891 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1224371925783104845316119005125940706173263799424199155024868537481011475686800356936426273528469856250199803890284069694221195776223621702051844858606343612656785191507907781 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G008082F01AtanSeries.hi) = N3.frac (1224371925783104845316119005125940706173263799424199155024868537481011475686800356936426273528469856250199803890284069694221195776223621702051844858606343612656785191507907781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G008082F01AtanShifted.lo = N3.frac (6121859628902113719455463704734809976626805139231733216463649827539901770288458293682720903112595111312098653132662552290106844266285571757956014641953597248060356225618663463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_292da379678ce7f2
  have hBridge21 : q11EdgeS005G008082F01AtanShifted.hi = N3.frac (1224371925783104845316119005125940706173263799424199155024868537481011475686800356936426273528469856250199803890284069694221195776223621702051844858606343612656785191507907781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c03cadce133480ea
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6121859628902113719455463704734809976626805139231733216463649827539901770288458293682720903112595111312098653132662552290106844266285571757956014641953597248060356225618663463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6121859628902113719455463704734809976626805139231733216463649827539901770288458293682720903112595111312098653132662552290106844266285571757956014641953597248060356225618663463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G008082F01AtanSeries.lo) = q11EdgeS005G008082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1224371925783104845316119005125940706173263799424199155024868537481011475686800356936426273528469856250199803890284069694221195776223621702051844858606343612656785191507907781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1224371925783104845316119005125940706173263799424199155024868537481011475686800356936426273528469856250199803890284069694221195776223621702051844858606343612656785191507907781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G008082F01AtanSeries.hi) = q11EdgeS005G008082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G008082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_fd3770066fbc78b0 : q11EdgeS005G008082F01AtanPositive.lo = N3.frac (3407902669908994540678474720447138985212622763362186156552687927853511955150139973585294916011507614047135561309286549187824647315722797379368909537116645216040198754921294651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d9de9132d2c76a12 : q11EdgeS005G008082F01AtanPositive.hi = N3.frac (17039513349558383210591229863096929335569999739646992943329931819614720310617380788763830218016816522836936623519600718499553216536709495348452852997216050660468155269159069657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F01AtanPositive_exact : atanP q11EdgeS005G008082F01AtanMagnitude = q11EdgeS005G008082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G008082F01AtanMagnitude q11EdgeS005G008082F01AtanReduced q11EdgeS005G008082F01AtanShifted q11EdgeS005G008082F01AtanPositive
    q11EdgeS005G008082F01AtanReduced_exact q11EdgeS005G008082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082F01AtanMagnitude = N3.frac (6655147873252373507941) (2933632821575000000000) := by simp only [q11EdgeS005G008082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 2933632821575000000000 < (6655147873252373507941 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G008082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G008082F01AtanShifted.lo = N3.frac (6121859628902113719455463704734809976626805139231733216463649827539901770288458293682720903112595111312098653132662552290106844266285571757956014641953597248060356225618663463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_292da379678ce7f2
  have hBridge24 : q11EdgeS005G008082F01AtanShifted.hi = N3.frac (1224371925783104845316119005125940706173263799424199155024868537481011475686800356936426273528469856250199803890284069694221195776223621702051844858606343612656785191507907781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c03cadce133480ea
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1224371925783104845316119005125940706173263799424199155024868537481011475686800356936426273528469856250199803890284069694221195776223621702051844858606343612656785191507907781 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3407902669908994540678474720447138985212622763362186156552687927853511955150139973585294916011507614047135561309286549187824647315722797379368909537116645216040198754921294651 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G008082F01AtanShifted.hi) = N3.frac (3407902669908994540678474720447138985212622763362186156552687927853511955150139973585294916011507614047135561309286549187824647315722797379368909537116645216040198754921294651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (6121859628902113719455463704734809976626805139231733216463649827539901770288458293682720903112595111312098653132662552290106844266285571757956014641953597248060356225618663463 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17039513349558383210591229863096929335569999739646992943329931819614720310617380788763830218016816522836936623519600718499553216536709495348452852997216050660468155269159069657 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G008082F01AtanShifted.lo) = N3.frac (17039513349558383210591229863096929335569999739646992943329931819614720310617380788763830218016816522836936623519600718499553216536709495348452852997216050660468155269159069657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G008082F01AtanPositive.lo = N3.frac (3407902669908994540678474720447138985212622763362186156552687927853511955150139973585294916011507614047135561309286549187824647315722797379368909537116645216040198754921294651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd3770066fbc78b0
  have hBridge46 : q11EdgeS005G008082F01AtanPositive.hi = N3.frac (17039513349558383210591229863096929335569999739646992943329931819614720310617380788763830218016816522836936623519600718499553216536709495348452852997216050660468155269159069657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9de9132d2c76a12
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3407902669908994540678474720447138985212622763362186156552687927853511955150139973585294916011507614047135561309286549187824647315722797379368909537116645216040198754921294651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3407902669908994540678474720447138985212622763362186156552687927853511955150139973585294916011507614047135561309286549187824647315722797379368909537116645216040198754921294651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G008082F01AtanShifted.hi) = q11EdgeS005G008082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (17039513349558383210591229863096929335569999739646992943329931819614720310617380788763830218016816522836936623519600718499553216536709495348452852997216050660468155269159069657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17039513349558383210591229863096929335569999739646992943329931819614720310617380788763830218016816522836936623519600718499553216536709495348452852997216050660468155269159069657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G008082F01AtanShifted.lo) = q11EdgeS005G008082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G008082F01AtanValue_exact : atanI q11EdgeS005G008082F01AtanArgument = q11EdgeS005G008082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G008082F01AtanArgument q11EdgeS005G008082F01AtanMagnitude q11EdgeS005G008082F01AtanPositive q11EdgeS005G008082F01AtanValue
    q11EdgeS005G008082F01AtanMagnitude_exact q11EdgeS005G008082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082F01AtanArgument = N3.frac (6655147873252373507941) (2933632821575000000000) := by simp only [q11EdgeS005G008082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 2933632821575000000000 ≤ (6655147873252373507941 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G008082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082F01AtanPositive.lo = N3.frac (3407902669908994540678474720447138985212622763362186156552687927853511955150139973585294916011507614047135561309286549187824647315722797379368909537116645216040198754921294651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd3770066fbc78b0
  have hBridge10 : q11EdgeS005G008082F01AtanPositive.hi = N3.frac (17039513349558383210591229863096929335569999739646992943329931819614720310617380788763830218016816522836936623519600718499553216536709495348452852997216050660468155269159069657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9de9132d2c76a12
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1270610940342 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3407902669908994540678474720447138985212622763362186156552687927853511955150139973585294916011507614047135561309286549187824647315722797379368909537116645216040198754921294651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2220923598161456394286800954882451975192530412329770894176760112281834457322124942017163115075848670775649664991718122176450415250698399214964246138603385274081172486331826176 rfl
  have hInt13 : (3407902669908994540678474720447138985212622763362186156552687927853511955150139973585294916011507614047135561309286549187824647315722797379368909537116645216040198754921294651 : Int) * 1099511627776 < ((1270610940342 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 728074000492177816408081642989532101039442406950426174668737081235972479858846364477174911100558384401584148738800745795753411171489751386779424366665453125918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS005G008082F01AtanPositive.lo) = N3.frac (1270610940342) 1099511627776 := root129_rdn_cert (1270610940342 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1270610940344 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (17039513349558383210591229863096929335569999739646992943329931819614720310617380788763830218016816522836936623519600718499553216536709495348452852997216050660468155269159069657 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11104638597055324422944317038670649993021424523631164622538151064671280016989262617631311666549751394832054081694066061217881710644764341420296780848883438205000089241839992831 rfl
  have hInt17 : (17039513349558383210591229863096929335569999739646992943329931819614720310617380788763830218016816522836936623519600718499553216536709495348452852997216050660468155269159069657 : Int) * 1099511627776 ≤ (1270610940344 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3640349396212846630530095950689270388138439572769820721689334902917754668915593914840378464332283881054114986958528278643137421466176411588421571677460753794999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS005G008082F01AtanPositive.hi) = N3.frac (1270610940344) 1099511627776 := root129_rup_cert (1270610940344 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G008082F01AtanValue.lo = N3.frac (635305470171) (549755813888) := by simp only [q11EdgeS005G008082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G008082F01AtanValue.hi = N3.frac (158826367543) (137438953472) := by simp only [q11EdgeS005G008082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1270610940342 : Int) * 549755813888 = (635305470171 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G008082F01AtanPositive.lo) = q11EdgeS005G008082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1270610940344 : Int) * 137438953472 = (158826367543 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G008082F01AtanPositive.hi) = q11EdgeS005G008082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G008082F01 : EV := ⟨⟨((394321962763 : Rat) / 274877906944), ((788643925529 : Rat) / 549755813888)⟩, ⟨((573415676027 : Rat) / 549755813888), ((1146831352055 : Rat) / 1099511627776)⟩, ⟨((635305470171 : Rat) / 549755813888), ((158826367543 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G008082F01AtU_exact : edge q11EdgeS005G008082F01U q11EdgeS005G008082Y = q11EdgeS005G008082F01 := by
  refine q11Edge082_exact q11EdgeS005G008082F01U q11EdgeS005G008082Y q11EdgeS005G008082F01LogArgument q11EdgeS005G008082F01AtanArgument q11EdgeS005G008082F01LogValue q11EdgeS005G008082F01AtanValue q11EdgeS005G008082F01
    q11EdgeS005G008082F01LogArgument_exact q11EdgeS005G008082F01AtanArgument_exact q11EdgeS005G008082F01LogValue_exact q11EdgeS005G008082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082F01U = N3.frac (6655147873252373507941) (2562896631539764045000) := by simp only [q11EdgeS005G008082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (2562896631539764045000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 2562896631539764045000 ≤ (6655147873252373507941 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G008082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (512579326307952809 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 512579326307952809 ≤ (586726564315000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G008082F01LogValue.lo = N3.frac (573415676027) (274877906944) := by simp only [q11EdgeS005G008082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G008082F01LogValue.hi = N3.frac (1146831352055) (549755813888) := by simp only [q11EdgeS005G008082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (573415676027 : Int) * (549755813888 : Int) = (573415676027 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F01LogValue.lo) = N3.frac (573415676027) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1146831352055 : Int) * (1099511627776 : Int) = (1146831352055 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F01LogValue.hi) = N3.frac (1146831352055) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G008082F01AtanValue.lo = N3.frac (635305470171) (549755813888) := by simp only [q11EdgeS005G008082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G008082F01AtanValue.hi = N3.frac (158826367543) (137438953472) := by simp only [q11EdgeS005G008082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((573415676027 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (23659862139 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F01LogValue.lo) - (1 : Rat)) = N3.frac (23659862139) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1408967323582956633194454056960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (6655147873252373507941 : Int) * (23659862139 : Int) * (1408967323582956633194454056960000 : Int) = (157459881195810202752419881745799 : Int) * 2562896631539764045000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F01LogValue.lo) - (1 : Rat))) = N3.frac (157459881195810202752419881745799) (1408967323582956633194454056960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (4403022886196739478732668928 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (586726564315000000 : Int) * (635305470171 : Int) * (4403022886196739478732668928 : Int) = (5824228059436821024185390625 : Int) * 512579326307952809 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G008082Y * q11EdgeS005G008082F01AtanValue.lo) = N3.frac (5824228059436821024185390625) (4403022886196739478732668928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1408967323582956633194454056960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (4403022886196739478732668928 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1408967323582956633194454056960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((157459881195810202752419881745799 : Int) * 4403022886196739478732668928 + (5824228059436821024185390625 : Int) * 1408967323582956633194454056960000) * (1408967323582956633194454056960000 : Int) = (2021212860215592930491744881745799 : Int) * 1408967323582956633194454056960000 * 4403022886196739478732668928 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082F01AtanValue.lo)) = N3.frac (2021212860215592930491744881745799) (1408967323582956633194454056960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1146831352055 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (47319724279 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F01LogValue.hi) - (1 : Rat)) = N3.frac (47319724279) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2817934647165913266388908113920000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (6655147873252373507941 : Int) * (47319724279 : Int) * (2817934647165913266388908113920000 : Int) = (314919762398275553378092136999539 : Int) * 2562896631539764045000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F01LogValue.hi) - (1 : Rat))) = N3.frac (314919762398275553378092136999539) (2817934647165913266388908113920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1100755721549184869683167232 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (586726564315000000 : Int) * (158826367543 : Int) * (1100755721549184869683167232 : Int) = (1456057014861497156688203125 : Int) * 512579326307952809 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G008082Y * q11EdgeS005G008082F01AtanValue.hi) = N3.frac (1456057014861497156688203125) (1100755721549184869683167232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2817934647165913266388908113920000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1100755721549184869683167232 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2817934647165913266388908113920000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((314919762398275553378092136999539 : Int) * 1100755721549184869683167232 + (1456057014861497156688203125 : Int) * 2817934647165913266388908113920000) * (2817934647165913266388908113920000 : Int) = (4042425720443708274499892136999539 : Int) * 2817934647165913266388908113920000 * 1100755721549184869683167232 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082F01AtanValue.hi)) = N3.frac (4042425720443708274499892136999539) (2817934647165913266388908113920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1408967323582956633194454056960000 : Nat) := by decide +kernel
  have hInt79 : (1577287851052 : Int) * 1408967323582956633194454056960000 ≤ (2021212860215592930491744881745799 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (2021212860215592930491744881745799 : Int) * 1099511627776 < ((1577287851052 : Int)+1) * 1408967323582956633194454056960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082F01AtanValue.lo))) = N3.frac (1577287851052) 1099511627776 := root129_rdn_cert (1577287851052 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2817934647165913266388908113920000 : Nat) := by decide +kernel
  have hInt83 : ((1577287851058 : Int)-1) * 2817934647165913266388908113920000 < (4042425720443708274499892136999539 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (4042425720443708274499892136999539 : Int) * 1099511627776 ≤ (1577287851058 : Int) * 2817934647165913266388908113920000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082F01AtanValue.hi))) = N3.frac (1577287851058) 1099511627776 := root129_rup_cert (1577287851058 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G008082F01.g.lo = N3.frac (394321962763) (274877906944) := by simp only [q11EdgeS005G008082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1577287851052 : Int) * 274877906944 = (394321962763 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082F01AtanValue.lo))) = q11EdgeS005G008082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G008082F01.g.hi = N3.frac (788643925529) (549755813888) := by simp only [q11EdgeS005G008082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1577287851058 : Int) * 549755813888 = (788643925529 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082F01AtanValue.hi))) = q11EdgeS005G008082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G008082F01.l.lo = N3.frac (573415676027) (549755813888) := by simp only [q11EdgeS005G008082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (573415676027 : Int) * 549755813888 = (573415676027 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F01LogValue.lo) = q11EdgeS005G008082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G008082F01.l.hi = N3.frac (1146831352055) (1099511627776) := by simp only [q11EdgeS005G008082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1146831352055 : Int) * 1099511627776 = (1146831352055 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F01LogValue.hi) = q11EdgeS005G008082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G008082F01.a.lo = N3.frac (635305470171) (549755813888) := by simp only [q11EdgeS005G008082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (635305470171 : Int) * 549755813888 = (635305470171 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G008082F01AtanValue.lo = q11EdgeS005G008082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G008082F01.a.hi = N3.frac (158826367543) (137438953472) := by simp only [q11EdgeS005G008082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (158826367543 : Int) * 137438953472 = (158826367543 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G008082F01AtanValue.hi = q11EdgeS005G008082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G008082F01_exact : edge (q11EdgeS005G008082X + frequencyEdge 1) q11EdgeS005G008082Y = q11EdgeS005G008082F01 := by
  rw [q11EdgeS005G008082F01U_exact]
  exact q11EdgeS005G008082F01AtU_exact

end Li2Lean.P0.Q11Data
end
