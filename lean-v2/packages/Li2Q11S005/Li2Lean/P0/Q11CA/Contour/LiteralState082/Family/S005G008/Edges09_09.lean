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

def q11EdgeS005G008082F00U : Rat := ((4092251241712609462941 : Rat) / 2562896631539764045000)
def q11EdgeS005G008082F00LogArgument : Rat := ((25352721757120489785125738766235060452369481 : Rat) / 6568439143957869066222210014274762025000000)
def q11EdgeS005G008082F00AtanArgument : Rat := ((4092251241712609462941 : Rat) / 2933632821575000000000)
theorem q11EdgeS005G008082F00U_exact : q11EdgeS005G008082X + frequencyEdge 0 = q11EdgeS005G008082F00U := by
  have hBridge1 : q11EdgeS005G008082X = N3.frac (2810802925942727440441) (2562896631539764045000) := by simp only [q11EdgeS005G008082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((2810802925942727440441 : Int) * 2 + (1 : Int) * 2562896631539764045000) * (2562896631539764045000 : Int) = (4092251241712609462941 : Int) * 2562896631539764045000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G008082X + frequencyEdge 0) = N3.frac (4092251241712609462941) (2562896631539764045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G008082F00U = N3.frac (4092251241712609462941) (2562896631539764045000) := by simp only [q11EdgeS005G008082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4092251241712609462941 : Int) * 2562896631539764045000 = (4092251241712609462941 : Int) * 2562896631539764045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G008082X + frequencyEdge 0) = q11EdgeS005G008082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G008082F00LogArgument_exact : q11EdgeS005G008082F00U ^ 2 + q11EdgeS005G008082Y ^ 2 = q11EdgeS005G008082F00LogArgument := by
  have hBridge1 : q11EdgeS005G008082F00U = N3.frac (4092251241712609462941) (2562896631539764045000) := by simp only [q11EdgeS005G008082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4092251241712609462941 : Int) * (4092251241712609462941 : Int) * (6568439143957869066222210014274762025000000 : Int) = (16746520225298393999645113766235060452369481 : Int) * 2562896631539764045000 * 2562896631539764045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082F00U * q11EdgeS005G008082F00U) = N3.frac (16746520225298393999645113766235060452369481) (6568439143957869066222210014274762025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F00U ^ 2) = (q11EdgeS005G008082F00U * q11EdgeS005G008082F00U) := pow_two q11EdgeS005G008082F00U
  have hBridge8 : (q11EdgeS005G008082F00U ^ 2) = N3.frac (16746520225298393999645113766235060452369481) (6568439143957869066222210014274762025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((16746520225298393999645113766235060452369481 : Int) * 262737565758314762648888400570990481 + (344248061272883831419225000000000000 : Int) * 6568439143957869066222210014274762025000000) * (6568439143957869066222210014274762025000000 : Int) = (25352721757120489785125738766235060452369481 : Int) * 6568439143957869066222210014274762025000000 * 262737565758314762648888400570990481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G008082F00U ^ 2) + (q11EdgeS005G008082Y ^ 2)) = N3.frac (25352721757120489785125738766235060452369481) (6568439143957869066222210014274762025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G008082F00LogArgument = N3.frac (25352721757120489785125738766235060452369481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (25352721757120489785125738766235060452369481 : Int) * 6568439143957869066222210014274762025000000 = (25352721757120489785125738766235060452369481 : Int) * 6568439143957869066222210014274762025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G008082F00U ^ 2) + (q11EdgeS005G008082Y ^ 2)) = q11EdgeS005G008082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G008082F00AtanArgument_exact : q11EdgeS005G008082F00U / q11EdgeS005G008082Y = q11EdgeS005G008082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G008082F00U = N3.frac (4092251241712609462941) (2562896631539764045000) := by simp only [q11EdgeS005G008082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082Y = N3.frac (586726564315000000) (512579326307952809) := by simp only [q11EdgeS005G008082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (586726564315000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (4092251241712609462941 : Int) * 512579326307952809 * (2933632821575000000000 : Int) = (4092251241712609462941 : Int) * 2562896631539764045000 * (586726564315000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082F00U / q11EdgeS005G008082Y) = N3.frac (4092251241712609462941) (2933632821575000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G008082F00AtanArgument = N3.frac (4092251241712609462941) (2933632821575000000000) := by simp only [q11EdgeS005G008082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4092251241712609462941 : Int) * 2933632821575000000000 = (4092251241712609462941 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G008082F00U / q11EdgeS005G008082Y) = q11EdgeS005G008082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G008082F00LogK : Int := 2
def q11EdgeS005G008082F00LogDown : Rat := ((1060967901079 : Rat) / 1099511627776)
def q11EdgeS005G008082F00LogUp : Rat := ((132620987635 : Rat) / 137438953472)
def q11EdgeS005G008082F00LogY : Rat := ((-38543726697 : Rat) / 2160479528855)
theorem q11EdgeS005G008082F00LogK_exact : logRed q11EdgeS005G008082F00LogArgument = q11EdgeS005G008082F00LogK := by
  have hBridge1 : q11EdgeS005G008082F00LogArgument = N3.frac (25352721757120489785125738766235060452369481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (6568439143957869066222210014274762025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (1719643375178126923772361497447608878068921 : Int) * 25352721757120489785125738766235060452369481 + (-6637442938398981890680159709390193980827363 : Int) * 6568439143957869066222210014274762025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G008082F00LogArgument.num = (25352721757120489785125738766235060452369481 : Int) ∧ q11EdgeS005G008082F00LogArgument.den = (6568439143957869066222210014274762025000000 : Nat) := N3.canonical hInt2 (1719643375178126923772361497447608878068921) (-6637442938398981890680159709390193980827363) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25352721757120489785125738766235060452369481 := by decide +kernel
  have hInt6 : (25352721757120489785125738766235060452369481 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 25352721757120489785125738766235060452369481 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6568439143957869066222210014274762025000000 := by decide +kernel
  have hInt9 : (6568439143957869066222210014274762025000000 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 6568439143957869066222210014274762025000000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (26273756575831476264888840057099048100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (25352721757120489785125738766235060452369481 : Int) * 1 * (26273756575831476264888840057099048100000000 : Int) = (25352721757120489785125738766235060452369481 : Int) * 6568439143957869066222210014274762025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082F00LogArgument / pow2z (2 : Int)) = N3.frac (25352721757120489785125738766235060452369481) (26273756575831476264888840057099048100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (26273756575831476264888840057099048100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (25352721757120489785125738766235060452369481 : Int) * 3 ≤ (4 : Int) * 26273756575831476264888840057099048100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G008082F00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (26273756575831476264888840057099048100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 26273756575831476264888840057099048100000000 ≤ (25352721757120489785125738766235060452369481 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G008082F00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G008082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G008082F00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25352721757120489785125738766235060452369481 : Int) - (Nat.log2 6568439143957869066222210014274762025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G008082F00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G008082F00LogDown_exact : rdn (q11EdgeS005G008082F00LogArgument / pow2z q11EdgeS005G008082F00LogK) = q11EdgeS005G008082F00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G008082F00LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G008082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G008082F00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F00LogArgument = N3.frac (25352721757120489785125738766235060452369481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (26273756575831476264888840057099048100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (25352721757120489785125738766235060452369481 : Int) * 1 * (26273756575831476264888840057099048100000000 : Int) = (25352721757120489785125738766235060452369481 : Int) * 6568439143957869066222210014274762025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082F00LogArgument / pow2z q11EdgeS005G008082F00LogK) = N3.frac (25352721757120489785125738766235060452369481) (26273756575831476264888840057099048100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (26273756575831476264888840057099048100000000 : Nat) := by decide +kernel
  have hInt17 : (1060967901079 : Int) * 26273756575831476264888840057099048100000000 ≤ (25352721757120489785125738766235060452369481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (25352721757120489785125738766235060452369481 : Int) * 1099511627776 < ((1060967901079 : Int)+1) * 26273756575831476264888840057099048100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G008082F00LogArgument / pow2z q11EdgeS005G008082F00LogK)) = N3.frac (1060967901079) 1099511627776 := root129_rdn_cert (1060967901079 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G008082F00LogDown = N3.frac (1060967901079) (1099511627776) := by simp only [q11EdgeS005G008082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1060967901079 : Int) * 1099511627776 = (1060967901079 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G008082F00LogArgument / pow2z q11EdgeS005G008082F00LogK)) = q11EdgeS005G008082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G008082F00LogUp_exact : rup (q11EdgeS005G008082F00LogArgument / pow2z q11EdgeS005G008082F00LogK) = q11EdgeS005G008082F00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G008082F00LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G008082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G008082F00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F00LogArgument = N3.frac (25352721757120489785125738766235060452369481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (26273756575831476264888840057099048100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (25352721757120489785125738766235060452369481 : Int) * 1 * (26273756575831476264888840057099048100000000 : Int) = (25352721757120489785125738766235060452369481 : Int) * 6568439143957869066222210014274762025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082F00LogArgument / pow2z q11EdgeS005G008082F00LogK) = N3.frac (25352721757120489785125738766235060452369481) (26273756575831476264888840057099048100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (26273756575831476264888840057099048100000000 : Nat) := by decide +kernel
  have hInt17 : ((1060967901080 : Int)-1) * 26273756575831476264888840057099048100000000 < (25352721757120489785125738766235060452369481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (25352721757120489785125738766235060452369481 : Int) * 1099511627776 ≤ (1060967901080 : Int) * 26273756575831476264888840057099048100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G008082F00LogArgument / pow2z q11EdgeS005G008082F00LogK)) = N3.frac (1060967901080) 1099511627776 := root129_rup_cert (1060967901080 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G008082F00LogUp = N3.frac (132620987635) (137438953472) := by simp only [q11EdgeS005G008082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1060967901080 : Int) * 137438953472 = (132620987635 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G008082F00LogArgument / pow2z q11EdgeS005G008082F00LogK)) = q11EdgeS005G008082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G008082F00LogY_exact : logCoordinate q11EdgeS005G008082F00LogDown = q11EdgeS005G008082F00LogY := by
  have hBridge1 : q11EdgeS005G008082F00LogDown = N3.frac (1060967901079) (1099511627776) := by simp only [q11EdgeS005G008082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1060967901079 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-38543726697 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G008082F00LogDown - (1 : Rat)) = N3.frac (-38543726697) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1060967901079 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2160479528855 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G008082F00LogDown + (1 : Rat)) = N3.frac (2160479528855) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2160479528855 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2160479528855 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-38543726697 : Int) * 1099511627776 * (2160479528855 : Int) = (-38543726697 : Int) * 1099511627776 * (2160479528855 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G008082F00LogDown - (1 : Rat)) / (q11EdgeS005G008082F00LogDown + (1 : Rat))) = N3.frac (-38543726697) (2160479528855) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G008082F00LogDown = ((q11EdgeS005G008082F00LogDown - (1 : Rat)) / (q11EdgeS005G008082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G008082F00LogDown = N3.frac (-38543726697) (2160479528855) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G008082F00LogY = N3.frac (-38543726697) (2160479528855) := by simp only [q11EdgeS005G008082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2160479528855 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2160479528855 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-38543726697 : Int) * 2160479528855 = (-38543726697 : Int) * 2160479528855 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G008082F00LogDown = q11EdgeS005G008082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G008082F00LogH0 : Rat := ((24374758589091704636827822358026334314756518394926122286485495513242325487130858230023517948197695931401564608304607932707524 : Rat) / 24372172383606175049357236930679373272342999189562287046063025231286587243016837535805896016746397512554291583014455185546875)
def q11EdgeS005G008082F00LogH1 : Rat := ((5222481098827767895410139246357698242199206336000751193376528111531453816211164860124892219655594283 : Rat) / 15664451222852195451244539884462894897799003837457842651205081974556491303563590572713345096450390625)
def q11EdgeS005G008082F00LogH2 : Rat := ((223780562369235187229850576578869448298406849920435887493897416543417411104 : Rat) / 1118648433463066084679086564237021354633555977006255173557226624269052046875)
def q11EdgeS005G008082F00LogH3 : Rat := ((239718102737086533304073033859390763860282919526167 : Rat) / 1677611318623132218585402361975878863203477519398125)
def q11EdgeS005G008082F00LogH4 : Rat := ((51357760310425987828489556 : Rat) / 462099507665550754983491475)
def q11EdgeS005G008082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G008082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G008082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G008082F00LogP1 : Rat := ((1485618867693030529809 : Rat) / 4667671794601522777611025)
def q11EdgeS005G008082F00LogP2 : Rat := ((2207063420045522150462803928053343237576481 : Rat) / 21787159982118600241368861843842582639006201550625)
def q11EdgeS005G008082F00LogP3 : Rat := ((3278855059014736036910166024071039316976978311018382984587822129 : Rat) / 101695312133006007698098778567001941330323270636932288505202420388095640625)
def q11EdgeS005G008082F00LogP4 : Rat := ((4871128940103036946174453506660449496599895808396528512876410715429876894550324343361 : Rat) / 474680340086430165189228481347360451448454661741146747006214605289590645562533047657980154437890625)
def q11EdgeS005G008082F00LogP5 : Rat := ((7236641060382625681362391924766256864311386788082812912219892704118706926683983640884346696479263861748049 : Rat) / 2215652034873288640850657902789033933849363562687480640551184111935144294819712503255081456067854319323117416637677744140625)
def q11EdgeS005G008082F00LogP6 : Rat := ((10750890498026528139345234343894303855137517438469861030521642093877178068969832981444937319415484451640044343930040727342092641 : Rat) / 10341936509829518919155712270167062201275965128495677152162509001509816718292286478743708621702206725522159715074381758204113821018851272129150390625)
theorem q11EdgeS005G008082F00LogH6_exact : hsum (q11EdgeS005G008082F00LogY ^ 2) 6 0 = q11EdgeS005G008082F00LogH6 := by
  have hBridge1 : q11EdgeS005G008082F00LogY = N3.frac (-38543726697) (2160479528855) := by simp only [q11EdgeS005G008082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2160479528855 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2160479528855 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4667671794601522777611025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-38543726697 : Int) * (-38543726697 : Int) * (4667671794601522777611025 : Int) = (1485618867693030529809 : Int) * 2160479528855 * 2160479528855 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogY) = N3.frac (1485618867693030529809) (4667671794601522777611025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F00LogY ^ 2) = (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogY) := pow_two q11EdgeS005G008082F00LogY
  have hBridge8 : (q11EdgeS005G008082F00LogY ^ 2) = N3.frac (1485618867693030529809) (4667671794601522777611025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G008082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G008082F00LogH5_exact : hsum (q11EdgeS005G008082F00LogY ^ 2) 5 1 = q11EdgeS005G008082F00LogH5 := by
  have hBridge1 : q11EdgeS005G008082F00LogY = N3.frac (-38543726697) (2160479528855) := by simp only [q11EdgeS005G008082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2160479528855 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2160479528855 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4667671794601522777611025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-38543726697 : Int) * (-38543726697 : Int) * (4667671794601522777611025 : Int) = (1485618867693030529809 : Int) * 2160479528855 * 2160479528855 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogY) = N3.frac (1485618867693030529809) (4667671794601522777611025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F00LogY ^ 2) = (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogY) := pow_two q11EdgeS005G008082F00LogY
  have hBridge8 : (q11EdgeS005G008082F00LogY ^ 2) = N3.frac (1485618867693030529809) (4667671794601522777611025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4667671794601522777611025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1485618867693030529809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4667671794601522777611025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082F00LogY ^ 2) * q11EdgeS005G008082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G008082F00LogY ^ 2) * q11EdgeS005G008082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G008082F00LogY ^ 2) * q11EdgeS005G008082F00LogH6)) = q11EdgeS005G008082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082F00LogY ^ 2) 5 0 q11EdgeS005G008082F00LogH6 q11EdgeS005G008082F00LogH5 q11EdgeS005G008082F00LogH6_exact hBridge32
theorem q11EdgeS005G008082F00LogH4_exact : hsum (q11EdgeS005G008082F00LogY ^ 2) 4 2 = q11EdgeS005G008082F00LogH4 := by
  have hBridge1 : q11EdgeS005G008082F00LogY = N3.frac (-38543726697) (2160479528855) := by simp only [q11EdgeS005G008082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2160479528855 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2160479528855 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4667671794601522777611025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-38543726697 : Int) * (-38543726697 : Int) * (4667671794601522777611025 : Int) = (1485618867693030529809 : Int) * 2160479528855 * 2160479528855 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogY) = N3.frac (1485618867693030529809) (4667671794601522777611025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F00LogY ^ 2) = (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogY) := pow_two q11EdgeS005G008082F00LogY
  have hBridge8 : (q11EdgeS005G008082F00LogY ^ 2) = N3.frac (1485618867693030529809) (4667671794601522777611025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F00LogH4 = N3.frac (51357760310425987828489556) (462099507665550754983491475) := by simp only [q11EdgeS005G008082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4667671794601522777611025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (51344389740616750553721275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1485618867693030529809 : Int) * (1 : Int) * (51344389740616750553721275 : Int) = (1485618867693030529809 : Int) * 4667671794601522777611025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082F00LogY ^ 2) * q11EdgeS005G008082F00LogH5) = N3.frac (1485618867693030529809) (51344389740616750553721275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (51344389740616750553721275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (462099507665550754983491475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 51344389740616750553721275 + (1485618867693030529809 : Int) * 9) * (462099507665550754983491475 : Int) = (51357760310425987828489556 : Int) * 9 * 51344389740616750553721275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G008082F00LogY ^ 2) * q11EdgeS005G008082F00LogH5)) = N3.frac (51357760310425987828489556) (462099507665550754983491475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (462099507665550754983491475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (462099507665550754983491475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (51357760310425987828489556 : Int) * 462099507665550754983491475 = (51357760310425987828489556 : Int) * 462099507665550754983491475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G008082F00LogY ^ 2) * q11EdgeS005G008082F00LogH5)) = q11EdgeS005G008082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082F00LogY ^ 2) 4 1 q11EdgeS005G008082F00LogH5 q11EdgeS005G008082F00LogH4 q11EdgeS005G008082F00LogH5_exact hBridge32
theorem q11EdgeS005G008082F00LogH3_exact : hsum (q11EdgeS005G008082F00LogY ^ 2) 3 3 = q11EdgeS005G008082F00LogH3 := by
  have hBridge1 : q11EdgeS005G008082F00LogY = N3.frac (-38543726697) (2160479528855) := by simp only [q11EdgeS005G008082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2160479528855 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2160479528855 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4667671794601522777611025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-38543726697 : Int) * (-38543726697 : Int) * (4667671794601522777611025 : Int) = (1485618867693030529809 : Int) * 2160479528855 * 2160479528855 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogY) = N3.frac (1485618867693030529809) (4667671794601522777611025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F00LogY ^ 2) = (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogY) := pow_two q11EdgeS005G008082F00LogY
  have hBridge8 : (q11EdgeS005G008082F00LogY ^ 2) = N3.frac (1485618867693030529809) (4667671794601522777611025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F00LogH3 = N3.frac (239718102737086533304073033859390763860282919526167) (1677611318623132218585402361975878863203477519398125) := by simp only [q11EdgeS005G008082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082F00LogH4 = N3.frac (51357760310425987828489556) (462099507665550754983491475) := by simp only [q11EdgeS005G008082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4667671794601522777611025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (462099507665550754983491475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (239658759803304602655057480282268409029068217056875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1485618867693030529809 : Int) * (51357760310425987828489556 : Int) * (239658759803304602655057480282268409029068217056875 : Int) = (8477561968847235573650511017479261602100352756 : Int) * 4667671794601522777611025 * 462099507665550754983491475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082F00LogY ^ 2) * q11EdgeS005G008082F00LogH4) = N3.frac (8477561968847235573650511017479261602100352756) (239658759803304602655057480282268409029068217056875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (239658759803304602655057480282268409029068217056875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1677611318623132218585402361975878863203477519398125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 239658759803304602655057480282268409029068217056875 + (8477561968847235573650511017479261602100352756 : Int) * 7) * (1677611318623132218585402361975878863203477519398125 : Int) = (239718102737086533304073033859390763860282919526167 : Int) * 7 * 239658759803304602655057480282268409029068217056875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G008082F00LogY ^ 2) * q11EdgeS005G008082F00LogH4)) = N3.frac (239718102737086533304073033859390763860282919526167) (1677611318623132218585402361975878863203477519398125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1677611318623132218585402361975878863203477519398125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1677611318623132218585402361975878863203477519398125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (239718102737086533304073033859390763860282919526167 : Int) * 1677611318623132218585402361975878863203477519398125 = (239718102737086533304073033859390763860282919526167 : Int) * 1677611318623132218585402361975878863203477519398125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G008082F00LogY ^ 2) * q11EdgeS005G008082F00LogH4)) = q11EdgeS005G008082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082F00LogY ^ 2) 3 2 q11EdgeS005G008082F00LogH4 q11EdgeS005G008082F00LogH3 q11EdgeS005G008082F00LogH4_exact hBridge32
theorem q11EdgeS005G008082F00LogH2_exact : hsum (q11EdgeS005G008082F00LogY ^ 2) 2 4 = q11EdgeS005G008082F00LogH2 := by
  have hBridge1 : q11EdgeS005G008082F00LogY = N3.frac (-38543726697) (2160479528855) := by simp only [q11EdgeS005G008082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2160479528855 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2160479528855 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4667671794601522777611025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-38543726697 : Int) * (-38543726697 : Int) * (4667671794601522777611025 : Int) = (1485618867693030529809 : Int) * 2160479528855 * 2160479528855 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogY) = N3.frac (1485618867693030529809) (4667671794601522777611025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F00LogY ^ 2) = (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogY) := pow_two q11EdgeS005G008082F00LogY
  have hBridge8 : (q11EdgeS005G008082F00LogY ^ 2) = N3.frac (1485618867693030529809) (4667671794601522777611025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F00LogH2 = N3.frac (223780562369235187229850576578869448298406849920435887493897416543417411104) (1118648433463066084679086564237021354633555977006255173557226624269052046875) := by simp only [q11EdgeS005G008082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082F00LogH3 = N3.frac (239718102737086533304073033859390763860282919526167) (1677611318623132218585402361975878863203477519398125) := by simp only [q11EdgeS005G008082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4667671794601522777611025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1677611318623132218585402361975878863203477519398125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1118648433463066084679086564237021354633555977006255173557226624269052046875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1485618867693030529809 : Int) * (239718102737086533304073033859390763860282919526167 : Int) * (1118648433463066084679086564237021354633555977006255173557226624269052046875 : Int) = (50875676621970294033263731465177371695654519184852782452091689607001729 : Int) * 4667671794601522777611025 * 1677611318623132218585402361975878863203477519398125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082F00LogY ^ 2) * q11EdgeS005G008082F00LogH3) = N3.frac (50875676621970294033263731465177371695654519184852782452091689607001729) (1118648433463066084679086564237021354633555977006255173557226624269052046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1118648433463066084679086564237021354633555977006255173557226624269052046875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1118648433463066084679086564237021354633555977006255173557226624269052046875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1118648433463066084679086564237021354633555977006255173557226624269052046875 + (50875676621970294033263731465177371695654519184852782452091689607001729 : Int) * 5) * (1118648433463066084679086564237021354633555977006255173557226624269052046875 : Int) = (223780562369235187229850576578869448298406849920435887493897416543417411104 : Int) * 5 * 1118648433463066084679086564237021354633555977006255173557226624269052046875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G008082F00LogY ^ 2) * q11EdgeS005G008082F00LogH3)) = N3.frac (223780562369235187229850576578869448298406849920435887493897416543417411104) (1118648433463066084679086564237021354633555977006255173557226624269052046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1118648433463066084679086564237021354633555977006255173557226624269052046875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1118648433463066084679086564237021354633555977006255173557226624269052046875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (223780562369235187229850576578869448298406849920435887493897416543417411104 : Int) * 1118648433463066084679086564237021354633555977006255173557226624269052046875 = (223780562369235187229850576578869448298406849920435887493897416543417411104 : Int) * 1118648433463066084679086564237021354633555977006255173557226624269052046875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G008082F00LogY ^ 2) * q11EdgeS005G008082F00LogH3)) = q11EdgeS005G008082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082F00LogY ^ 2) 2 3 q11EdgeS005G008082F00LogH3 q11EdgeS005G008082F00LogH2 q11EdgeS005G008082F00LogH3_exact hBridge32
theorem q11EdgeS005G008082F00LogH1_exact : hsum (q11EdgeS005G008082F00LogY ^ 2) 1 5 = q11EdgeS005G008082F00LogH1 := by
  have hBridge1 : q11EdgeS005G008082F00LogY = N3.frac (-38543726697) (2160479528855) := by simp only [q11EdgeS005G008082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2160479528855 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2160479528855 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4667671794601522777611025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-38543726697 : Int) * (-38543726697 : Int) * (4667671794601522777611025 : Int) = (1485618867693030529809 : Int) * 2160479528855 * 2160479528855 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogY) = N3.frac (1485618867693030529809) (4667671794601522777611025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F00LogY ^ 2) = (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogY) := pow_two q11EdgeS005G008082F00LogY
  have hBridge8 : (q11EdgeS005G008082F00LogY ^ 2) = N3.frac (1485618867693030529809) (4667671794601522777611025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F00LogH1 = N3.frac (5222481098827767895410139246357698242199206336000751193376528111531453816211164860124892219655594283) (15664451222852195451244539884462894897799003837457842651205081974556491303563590572713345096450390625) := by simp only [q11EdgeS005G008082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082F00LogH2 = N3.frac (223780562369235187229850576578869448298406849920435887493897416543417411104) (1118648433463066084679086564237021354633555977006255173557226624269052046875) := by simp only [q11EdgeS005G008082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4667671794601522777611025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1118648433463066084679086564237021354633555977006255173557226624269052046875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5221483740950731817081513294820964965933001279152614217068360658185497101187863524237781698816796875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1485618867693030529809 : Int) * (223780562369235187229850576578869448298406849920435887493897416543417411104 : Int) * (5221483740950731817081513294820964965933001279152614217068360658185497101187863524237781698816796875 : Int) = (332452625678692776208650512244425422068352282712325436055817781985571674433778629036840279599136 : Int) * 4667671794601522777611025 * 1118648433463066084679086564237021354633555977006255173557226624269052046875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082F00LogY ^ 2) * q11EdgeS005G008082F00LogH2) = N3.frac (332452625678692776208650512244425422068352282712325436055817781985571674433778629036840279599136) (5221483740950731817081513294820964965933001279152614217068360658185497101187863524237781698816796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5221483740950731817081513294820964965933001279152614217068360658185497101187863524237781698816796875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (15664451222852195451244539884462894897799003837457842651205081974556491303563590572713345096450390625 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5221483740950731817081513294820964965933001279152614217068360658185497101187863524237781698816796875 + (332452625678692776208650512244425422068352282712325436055817781985571674433778629036840279599136 : Int) * 3) * (15664451222852195451244539884462894897799003837457842651205081974556491303563590572713345096450390625 : Int) = (5222481098827767895410139246357698242199206336000751193376528111531453816211164860124892219655594283 : Int) * 3 * 5221483740950731817081513294820964965933001279152614217068360658185497101187863524237781698816796875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G008082F00LogY ^ 2) * q11EdgeS005G008082F00LogH2)) = N3.frac (5222481098827767895410139246357698242199206336000751193376528111531453816211164860124892219655594283) (15664451222852195451244539884462894897799003837457842651205081974556491303563590572713345096450390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15664451222852195451244539884462894897799003837457842651205081974556491303563590572713345096450390625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15664451222852195451244539884462894897799003837457842651205081974556491303563590572713345096450390625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5222481098827767895410139246357698242199206336000751193376528111531453816211164860124892219655594283 : Int) * 15664451222852195451244539884462894897799003837457842651205081974556491303563590572713345096450390625 = (5222481098827767895410139246357698242199206336000751193376528111531453816211164860124892219655594283 : Int) * 15664451222852195451244539884462894897799003837457842651205081974556491303563590572713345096450390625 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G008082F00LogY ^ 2) * q11EdgeS005G008082F00LogH2)) = q11EdgeS005G008082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082F00LogY ^ 2) 1 4 q11EdgeS005G008082F00LogH2 q11EdgeS005G008082F00LogH1 q11EdgeS005G008082F00LogH2_exact hBridge32
theorem q11EdgeS005G008082F00LogH0_exact : hsum (q11EdgeS005G008082F00LogY ^ 2) 0 6 = q11EdgeS005G008082F00LogH0 := by
  have hBridge1 : q11EdgeS005G008082F00LogY = N3.frac (-38543726697) (2160479528855) := by simp only [q11EdgeS005G008082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2160479528855 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2160479528855 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4667671794601522777611025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-38543726697 : Int) * (-38543726697 : Int) * (4667671794601522777611025 : Int) = (1485618867693030529809 : Int) * 2160479528855 * 2160479528855 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogY) = N3.frac (1485618867693030529809) (4667671794601522777611025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F00LogY ^ 2) = (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogY) := pow_two q11EdgeS005G008082F00LogY
  have hBridge8 : (q11EdgeS005G008082F00LogY ^ 2) = N3.frac (1485618867693030529809) (4667671794601522777611025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F00LogH0 = N3.frac (24374758589091704636827822358026334314756518394926122286485495513242325487130858230023517948197695931401564608304607932707524) (24372172383606175049357236930679373272342999189562287046063025231286587243016837535805896016746397512554291583014455185546875) := by simp only [q11EdgeS005G008082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082F00LogH1 = N3.frac (5222481098827767895410139246357698242199206336000751193376528111531453816211164860124892219655594283) (15664451222852195451244539884462894897799003837457842651205081974556491303563590572713345096450390625) := by simp only [q11EdgeS005G008082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4667671794601522777611025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15664451222852195451244539884462894897799003837457842651205081974556491303563590572713345096450390625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (24372172383606175049357236930679373272342999189562287046063025231286587243016837535805896016746397512554291583014455185546875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1485618867693030529809 : Int) * (5222481098827767895410139246357698242199206336000751193376528111531453816211164860124892219655594283 : Int) * (24372172383606175049357236930679373272342999189562287046063025231286587243016837535805896016746397512554291583014455185546875 : Int) = (2586205485529587470585427346961042413519205363835240422470281955738244114020694217621931451298418847273025290152747160649 : Int) * 4667671794601522777611025 * 15664451222852195451244539884462894897799003837457842651205081974556491303563590572713345096450390625 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082F00LogY ^ 2) * q11EdgeS005G008082F00LogH1) = N3.frac (2586205485529587470585427346961042413519205363835240422470281955738244114020694217621931451298418847273025290152747160649) (24372172383606175049357236930679373272342999189562287046063025231286587243016837535805896016746397512554291583014455185546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (24372172383606175049357236930679373272342999189562287046063025231286587243016837535805896016746397512554291583014455185546875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (24372172383606175049357236930679373272342999189562287046063025231286587243016837535805896016746397512554291583014455185546875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 24372172383606175049357236930679373272342999189562287046063025231286587243016837535805896016746397512554291583014455185546875 + (2586205485529587470585427346961042413519205363835240422470281955738244114020694217621931451298418847273025290152747160649 : Int) * 1) * (24372172383606175049357236930679373272342999189562287046063025231286587243016837535805896016746397512554291583014455185546875 : Int) = (24374758589091704636827822358026334314756518394926122286485495513242325487130858230023517948197695931401564608304607932707524 : Int) * 1 * 24372172383606175049357236930679373272342999189562287046063025231286587243016837535805896016746397512554291583014455185546875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G008082F00LogY ^ 2) * q11EdgeS005G008082F00LogH1)) = N3.frac (24374758589091704636827822358026334314756518394926122286485495513242325487130858230023517948197695931401564608304607932707524) (24372172383606175049357236930679373272342999189562287046063025231286587243016837535805896016746397512554291583014455185546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24372172383606175049357236930679373272342999189562287046063025231286587243016837535805896016746397512554291583014455185546875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (24372172383606175049357236930679373272342999189562287046063025231286587243016837535805896016746397512554291583014455185546875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (24374758589091704636827822358026334314756518394926122286485495513242325487130858230023517948197695931401564608304607932707524 : Int) * 24372172383606175049357236930679373272342999189562287046063025231286587243016837535805896016746397512554291583014455185546875 = (24374758589091704636827822358026334314756518394926122286485495513242325487130858230023517948197695931401564608304607932707524 : Int) * 24372172383606175049357236930679373272342999189562287046063025231286587243016837535805896016746397512554291583014455185546875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G008082F00LogY ^ 2) * q11EdgeS005G008082F00LogH1)) = q11EdgeS005G008082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082F00LogY ^ 2) 0 5 q11EdgeS005G008082F00LogH1 q11EdgeS005G008082F00LogH0 q11EdgeS005G008082F00LogH1_exact hBridge32
theorem q11EdgeS005G008082F00LogP0_exact : (q11EdgeS005G008082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G008082F00LogP0 := by
  have hBridge1 : q11EdgeS005G008082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G008082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G008082F00LogP1_exact : (q11EdgeS005G008082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G008082F00LogP1 := by
  have hBridge1 : q11EdgeS005G008082F00LogP1 = N3.frac (1485618867693030529809) (4667671794601522777611025) := by simp only [q11EdgeS005G008082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082F00LogY = N3.frac (-38543726697) (2160479528855) := by simp only [q11EdgeS005G008082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2160479528855 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2160479528855 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4667671794601522777611025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-38543726697 : Int) * (-38543726697 : Int) * (4667671794601522777611025 : Int) = (1485618867693030529809 : Int) * 2160479528855 * 2160479528855 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogY) = N3.frac (1485618867693030529809) (4667671794601522777611025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F00LogY ^ 2) = (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogY) := pow_two q11EdgeS005G008082F00LogY
  have hBridge10 : (q11EdgeS005G008082F00LogY ^ 2) = N3.frac (1485618867693030529809) (4667671794601522777611025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4667671794601522777611025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4667671794601522777611025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1485618867693030529809 : Int) * (4667671794601522777611025 : Int) = (1485618867693030529809 : Int) * 1 * 4667671794601522777611025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082F00LogP0 * (q11EdgeS005G008082F00LogY ^ 2)) = N3.frac (1485618867693030529809) (4667671794601522777611025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4667671794601522777611025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4667671794601522777611025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1485618867693030529809 : Int) * 4667671794601522777611025 = (1485618867693030529809 : Int) * 4667671794601522777611025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082F00LogP0 * (q11EdgeS005G008082F00LogY ^ 2)) = q11EdgeS005G008082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F00LogY ^ 2) 0 q11EdgeS005G008082F00LogP0 q11EdgeS005G008082F00LogP1 q11EdgeS005G008082F00LogP0_exact hBridge19
theorem q11EdgeS005G008082F00LogP2_exact : (q11EdgeS005G008082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G008082F00LogP2 := by
  have hBridge1 : q11EdgeS005G008082F00LogP2 = N3.frac (2207063420045522150462803928053343237576481) (21787159982118600241368861843842582639006201550625) := by simp only [q11EdgeS005G008082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082F00LogP1 = N3.frac (1485618867693030529809) (4667671794601522777611025) := by simp only [q11EdgeS005G008082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082F00LogY = N3.frac (-38543726697) (2160479528855) := by simp only [q11EdgeS005G008082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2160479528855 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2160479528855 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4667671794601522777611025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-38543726697 : Int) * (-38543726697 : Int) * (4667671794601522777611025 : Int) = (1485618867693030529809 : Int) * 2160479528855 * 2160479528855 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogY) = N3.frac (1485618867693030529809) (4667671794601522777611025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F00LogY ^ 2) = (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogY) := pow_two q11EdgeS005G008082F00LogY
  have hBridge10 : (q11EdgeS005G008082F00LogY ^ 2) = N3.frac (1485618867693030529809) (4667671794601522777611025) := hBridge9.trans hBridge8
  have hInt11 : (4667671794601522777611025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4667671794601522777611025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (21787159982118600241368861843842582639006201550625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1485618867693030529809 : Int) * (1485618867693030529809 : Int) * (21787159982118600241368861843842582639006201550625 : Int) = (2207063420045522150462803928053343237576481 : Int) * 4667671794601522777611025 * 4667671794601522777611025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082F00LogP1 * (q11EdgeS005G008082F00LogY ^ 2)) = N3.frac (2207063420045522150462803928053343237576481) (21787159982118600241368861843842582639006201550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21787159982118600241368861843842582639006201550625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (21787159982118600241368861843842582639006201550625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2207063420045522150462803928053343237576481 : Int) * 21787159982118600241368861843842582639006201550625 = (2207063420045522150462803928053343237576481 : Int) * 21787159982118600241368861843842582639006201550625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082F00LogP1 * (q11EdgeS005G008082F00LogY ^ 2)) = q11EdgeS005G008082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F00LogY ^ 2) 1 q11EdgeS005G008082F00LogP1 q11EdgeS005G008082F00LogP2 q11EdgeS005G008082F00LogP1_exact hBridge19
theorem q11EdgeS005G008082F00LogP3_exact : (q11EdgeS005G008082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G008082F00LogP3 := by
  have hBridge1 : q11EdgeS005G008082F00LogP3 = N3.frac (3278855059014736036910166024071039316976978311018382984587822129) (101695312133006007698098778567001941330323270636932288505202420388095640625) := by simp only [q11EdgeS005G008082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082F00LogP2 = N3.frac (2207063420045522150462803928053343237576481) (21787159982118600241368861843842582639006201550625) := by simp only [q11EdgeS005G008082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082F00LogY = N3.frac (-38543726697) (2160479528855) := by simp only [q11EdgeS005G008082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2160479528855 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2160479528855 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4667671794601522777611025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-38543726697 : Int) * (-38543726697 : Int) * (4667671794601522777611025 : Int) = (1485618867693030529809 : Int) * 2160479528855 * 2160479528855 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogY) = N3.frac (1485618867693030529809) (4667671794601522777611025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F00LogY ^ 2) = (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogY) := pow_two q11EdgeS005G008082F00LogY
  have hBridge10 : (q11EdgeS005G008082F00LogY ^ 2) = N3.frac (1485618867693030529809) (4667671794601522777611025) := hBridge9.trans hBridge8
  have hInt11 : (21787159982118600241368861843842582639006201550625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4667671794601522777611025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (101695312133006007698098778567001941330323270636932288505202420388095640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2207063420045522150462803928053343237576481 : Int) * (1485618867693030529809 : Int) * (101695312133006007698098778567001941330323270636932288505202420388095640625 : Int) = (3278855059014736036910166024071039316976978311018382984587822129 : Int) * 21787159982118600241368861843842582639006201550625 * 4667671794601522777611025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082F00LogP2 * (q11EdgeS005G008082F00LogY ^ 2)) = N3.frac (3278855059014736036910166024071039316976978311018382984587822129) (101695312133006007698098778567001941330323270636932288505202420388095640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (101695312133006007698098778567001941330323270636932288505202420388095640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (101695312133006007698098778567001941330323270636932288505202420388095640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3278855059014736036910166024071039316976978311018382984587822129 : Int) * 101695312133006007698098778567001941330323270636932288505202420388095640625 = (3278855059014736036910166024071039316976978311018382984587822129 : Int) * 101695312133006007698098778567001941330323270636932288505202420388095640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082F00LogP2 * (q11EdgeS005G008082F00LogY ^ 2)) = q11EdgeS005G008082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F00LogY ^ 2) 2 q11EdgeS005G008082F00LogP2 q11EdgeS005G008082F00LogP3 q11EdgeS005G008082F00LogP2_exact hBridge19
theorem q11EdgeS005G008082F00LogP4_exact : (q11EdgeS005G008082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G008082F00LogP4 := by
  have hBridge1 : q11EdgeS005G008082F00LogP4 = N3.frac (4871128940103036946174453506660449496599895808396528512876410715429876894550324343361) (474680340086430165189228481347360451448454661741146747006214605289590645562533047657980154437890625) := by simp only [q11EdgeS005G008082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082F00LogP3 = N3.frac (3278855059014736036910166024071039316976978311018382984587822129) (101695312133006007698098778567001941330323270636932288505202420388095640625) := by simp only [q11EdgeS005G008082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082F00LogY = N3.frac (-38543726697) (2160479528855) := by simp only [q11EdgeS005G008082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2160479528855 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2160479528855 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4667671794601522777611025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-38543726697 : Int) * (-38543726697 : Int) * (4667671794601522777611025 : Int) = (1485618867693030529809 : Int) * 2160479528855 * 2160479528855 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogY) = N3.frac (1485618867693030529809) (4667671794601522777611025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F00LogY ^ 2) = (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogY) := pow_two q11EdgeS005G008082F00LogY
  have hBridge10 : (q11EdgeS005G008082F00LogY ^ 2) = N3.frac (1485618867693030529809) (4667671794601522777611025) := hBridge9.trans hBridge8
  have hInt11 : (101695312133006007698098778567001941330323270636932288505202420388095640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4667671794601522777611025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (474680340086430165189228481347360451448454661741146747006214605289590645562533047657980154437890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3278855059014736036910166024071039316976978311018382984587822129 : Int) * (1485618867693030529809 : Int) * (474680340086430165189228481347360451448454661741146747006214605289590645562533047657980154437890625 : Int) = (4871128940103036946174453506660449496599895808396528512876410715429876894550324343361 : Int) * 101695312133006007698098778567001941330323270636932288505202420388095640625 * 4667671794601522777611025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082F00LogP3 * (q11EdgeS005G008082F00LogY ^ 2)) = N3.frac (4871128940103036946174453506660449496599895808396528512876410715429876894550324343361) (474680340086430165189228481347360451448454661741146747006214605289590645562533047657980154437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (474680340086430165189228481347360451448454661741146747006214605289590645562533047657980154437890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (474680340086430165189228481347360451448454661741146747006214605289590645562533047657980154437890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4871128940103036946174453506660449496599895808396528512876410715429876894550324343361 : Int) * 474680340086430165189228481347360451448454661741146747006214605289590645562533047657980154437890625 = (4871128940103036946174453506660449496599895808396528512876410715429876894550324343361 : Int) * 474680340086430165189228481347360451448454661741146747006214605289590645562533047657980154437890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082F00LogP3 * (q11EdgeS005G008082F00LogY ^ 2)) = q11EdgeS005G008082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F00LogY ^ 2) 3 q11EdgeS005G008082F00LogP3 q11EdgeS005G008082F00LogP4 q11EdgeS005G008082F00LogP3_exact hBridge19
theorem q11EdgeS005G008082F00LogP5_exact : (q11EdgeS005G008082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G008082F00LogP5 := by
  have hBridge1 : q11EdgeS005G008082F00LogP5 = N3.frac (7236641060382625681362391924766256864311386788082812912219892704118706926683983640884346696479263861748049) (2215652034873288640850657902789033933849363562687480640551184111935144294819712503255081456067854319323117416637677744140625) := by simp only [q11EdgeS005G008082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082F00LogP4 = N3.frac (4871128940103036946174453506660449496599895808396528512876410715429876894550324343361) (474680340086430165189228481347360451448454661741146747006214605289590645562533047657980154437890625) := by simp only [q11EdgeS005G008082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082F00LogY = N3.frac (-38543726697) (2160479528855) := by simp only [q11EdgeS005G008082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2160479528855 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2160479528855 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4667671794601522777611025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-38543726697 : Int) * (-38543726697 : Int) * (4667671794601522777611025 : Int) = (1485618867693030529809 : Int) * 2160479528855 * 2160479528855 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogY) = N3.frac (1485618867693030529809) (4667671794601522777611025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F00LogY ^ 2) = (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogY) := pow_two q11EdgeS005G008082F00LogY
  have hBridge10 : (q11EdgeS005G008082F00LogY ^ 2) = N3.frac (1485618867693030529809) (4667671794601522777611025) := hBridge9.trans hBridge8
  have hInt11 : (474680340086430165189228481347360451448454661741146747006214605289590645562533047657980154437890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4667671794601522777611025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2215652034873288640850657902789033933849363562687480640551184111935144294819712503255081456067854319323117416637677744140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4871128940103036946174453506660449496599895808396528512876410715429876894550324343361 : Int) * (1485618867693030529809 : Int) * (2215652034873288640850657902789033933849363562687480640551184111935144294819712503255081456067854319323117416637677744140625 : Int) = (7236641060382625681362391924766256864311386788082812912219892704118706926683983640884346696479263861748049 : Int) * 474680340086430165189228481347360451448454661741146747006214605289590645562533047657980154437890625 * 4667671794601522777611025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082F00LogP4 * (q11EdgeS005G008082F00LogY ^ 2)) = N3.frac (7236641060382625681362391924766256864311386788082812912219892704118706926683983640884346696479263861748049) (2215652034873288640850657902789033933849363562687480640551184111935144294819712503255081456067854319323117416637677744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2215652034873288640850657902789033933849363562687480640551184111935144294819712503255081456067854319323117416637677744140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2215652034873288640850657902789033933849363562687480640551184111935144294819712503255081456067854319323117416637677744140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7236641060382625681362391924766256864311386788082812912219892704118706926683983640884346696479263861748049 : Int) * 2215652034873288640850657902789033933849363562687480640551184111935144294819712503255081456067854319323117416637677744140625 = (7236641060382625681362391924766256864311386788082812912219892704118706926683983640884346696479263861748049 : Int) * 2215652034873288640850657902789033933849363562687480640551184111935144294819712503255081456067854319323117416637677744140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082F00LogP4 * (q11EdgeS005G008082F00LogY ^ 2)) = q11EdgeS005G008082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F00LogY ^ 2) 4 q11EdgeS005G008082F00LogP4 q11EdgeS005G008082F00LogP5 q11EdgeS005G008082F00LogP4_exact hBridge19
theorem q11EdgeS005G008082F00LogP6_exact : (q11EdgeS005G008082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G008082F00LogP6 := by
  have hBridge1 : q11EdgeS005G008082F00LogP6 = N3.frac (10750890498026528139345234343894303855137517438469861030521642093877178068969832981444937319415484451640044343930040727342092641) (10341936509829518919155712270167062201275965128495677152162509001509816718292286478743708621702206725522159715074381758204113821018851272129150390625) := by simp only [q11EdgeS005G008082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082F00LogP5 = N3.frac (7236641060382625681362391924766256864311386788082812912219892704118706926683983640884346696479263861748049) (2215652034873288640850657902789033933849363562687480640551184111935144294819712503255081456067854319323117416637677744140625) := by simp only [q11EdgeS005G008082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082F00LogY = N3.frac (-38543726697) (2160479528855) := by simp only [q11EdgeS005G008082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2160479528855 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2160479528855 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4667671794601522777611025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-38543726697 : Int) * (-38543726697 : Int) * (4667671794601522777611025 : Int) = (1485618867693030529809 : Int) * 2160479528855 * 2160479528855 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogY) = N3.frac (1485618867693030529809) (4667671794601522777611025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F00LogY ^ 2) = (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogY) := pow_two q11EdgeS005G008082F00LogY
  have hBridge10 : (q11EdgeS005G008082F00LogY ^ 2) = N3.frac (1485618867693030529809) (4667671794601522777611025) := hBridge9.trans hBridge8
  have hInt11 : (2215652034873288640850657902789033933849363562687480640551184111935144294819712503255081456067854319323117416637677744140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4667671794601522777611025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10341936509829518919155712270167062201275965128495677152162509001509816718292286478743708621702206725522159715074381758204113821018851272129150390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7236641060382625681362391924766256864311386788082812912219892704118706926683983640884346696479263861748049 : Int) * (1485618867693030529809 : Int) * (10341936509829518919155712270167062201275965128495677152162509001509816718292286478743708621702206725522159715074381758204113821018851272129150390625 : Int) = (10750890498026528139345234343894303855137517438469861030521642093877178068969832981444937319415484451640044343930040727342092641 : Int) * 2215652034873288640850657902789033933849363562687480640551184111935144294819712503255081456067854319323117416637677744140625 * 4667671794601522777611025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082F00LogP5 * (q11EdgeS005G008082F00LogY ^ 2)) = N3.frac (10750890498026528139345234343894303855137517438469861030521642093877178068969832981444937319415484451640044343930040727342092641) (10341936509829518919155712270167062201275965128495677152162509001509816718292286478743708621702206725522159715074381758204113821018851272129150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10341936509829518919155712270167062201275965128495677152162509001509816718292286478743708621702206725522159715074381758204113821018851272129150390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10341936509829518919155712270167062201275965128495677152162509001509816718292286478743708621702206725522159715074381758204113821018851272129150390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10750890498026528139345234343894303855137517438469861030521642093877178068969832981444937319415484451640044343930040727342092641 : Int) * 10341936509829518919155712270167062201275965128495677152162509001509816718292286478743708621702206725522159715074381758204113821018851272129150390625 = (10750890498026528139345234343894303855137517438469861030521642093877178068969832981444937319415484451640044343930040727342092641 : Int) * 10341936509829518919155712270167062201275965128495677152162509001509816718292286478743708621702206725522159715074381758204113821018851272129150390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082F00LogP5 * (q11EdgeS005G008082F00LogY ^ 2)) = q11EdgeS005G008082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F00LogY ^ 2) 5 q11EdgeS005G008082F00LogP5 q11EdgeS005G008082F00LogP6 q11EdgeS005G008082F00LogP5_exact hBridge19
def q11EdgeS005G008082F00LogPositive : QI := ⟨((371252811515 : Rat) / 274877906944), ((742505623031 : Rat) / 549755813888)⟩
theorem q11EdgeS005G008082F00LogPositive_exact : logPos q11EdgeS005G008082F00LogArgument q11EdgeS005G008082F00LogK = q11EdgeS005G008082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G008082F00LogArgument q11EdgeS005G008082F00LogK q11EdgeS005G008082F00LogDown q11EdgeS005G008082F00LogUp q11EdgeS005G008082F00LogY q11EdgeS005G008082F00LogH0 q11EdgeS005G008082F00LogP6 q11EdgeS005G008082F00LogPositive
    q11EdgeS005G008082F00LogDown_exact q11EdgeS005G008082F00LogUp_exact q11EdgeS005G008082F00LogY_exact q11EdgeS005G008082F00LogH0_exact q11EdgeS005G008082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082F00LogDown = N3.frac (1060967901079) (1099511627776) := by simp only [q11EdgeS005G008082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G008082F00LogUp = N3.frac (132620987635) (137438953472) := by simp only [q11EdgeS005G008082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G008082F00LogY = N3.frac (-38543726697) (2160479528855) := by simp only [q11EdgeS005G008082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G008082F00LogH0 = N3.frac (24374758589091704636827822358026334314756518394926122286485495513242325487130858230023517948197695931401564608304607932707524) (24372172383606175049357236930679373272342999189562287046063025231286587243016837535805896016746397512554291583014455185546875) := by simp only [q11EdgeS005G008082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G008082F00LogP6 = N3.frac (10750890498026528139345234343894303855137517438469861030521642093877178068969832981444937319415484451640044343930040727342092641) (10341936509829518919155712270167062201275965128495677152162509001509816718292286478743708621702206725522159715074381758204113821018851272129150390625) := by simp only [q11EdgeS005G008082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1060967901079 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G008082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2160479528855 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-38543726697 : Int) * 1 < (0 : Int) * 2160479528855 := by decide +kernel
  have hBridge16 : q11EdgeS005G008082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G008082F00LogY) = N3.frac (38543726697) (2160479528855) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-38543726697) (2160479528855))
  have hInt18 : (2160479528855 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (24372172383606175049357236930679373272342999189562287046063025231286587243016837535805896016746397512554291583014455185546875 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (52655579508506311396503979614578778662498282491023176750954514434326023412273870548190001418991378087941839826879362259924824105517578125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-38543726697 : Int) * (24374758589091704636827822358026334314756518394926122286485495513242325487130858230023517948197695931401564608304607932707524 : Int) * (52655579508506311396503979614578778662498282491023176750954514434326023412273870548190001418991378087941839826879362259924824105517578125 : Int) = (-939494033363303988991739226013433114156728019113285568916297675717031937908689190293079635677806195705050766420680664684016972291568228 : Int) * 2160479528855 * 24372172383606175049357236930679373272342999189562287046063025231286587243016837535805896016746397512554291583014455185546875 := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogH0) = N3.frac (-939494033363303988991739226013433114156728019113285568916297675717031937908689190293079635677806195705050766420680664684016972291568228) (52655579508506311396503979614578778662498282491023176750954514434326023412273870548190001418991378087941839826879362259924824105517578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (52655579508506311396503979614578778662498282491023176750954514434326023412273870548190001418991378087941839826879362259924824105517578125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (52655579508506311396503979614578778662498282491023176750954514434326023412273870548190001418991378087941839826879362259924824105517578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-939494033363303988991739226013433114156728019113285568916297675717031937908689190293079635677806195705050766420680664684016972291568228 : Int) * (52655579508506311396503979614578778662498282491023176750954514434326023412273870548190001418991378087941839826879362259924824105517578125 : Int) = (-1878988066726607977983478452026866228313456038226571137832595351434063875817378380586159271355612391410101532841361329368033944583136456 : Int) * 1 * 52655579508506311396503979614578778662498282491023176750954514434326023412273870548190001418991378087941839826879362259924824105517578125 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogH0)) = N3.frac (-1878988066726607977983478452026866228313456038226571137832595351434063875817378380586159271355612391410101532841361329368033944583136456) (52655579508506311396503979614578778662498282491023176750954514434326023412273870548190001418991378087941839826879362259924824105517578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2160479528855 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (10341936509829518919155712270167062201275965128495677152162509001509816718292286478743708621702206725522159715074381758204113821018851272129150390625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22343542118204802110828842079832477016752176320647750108608245591976625307193521351776894575310585014469927925085961342245230358957601592482904228648939208984375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (38543726697 : Int) * (10750890498026528139345234343894303855137517438469861030521642093877178068969832981444937319415484451640044343930040727342092641 : Int) * (22343542118204802110828842079832477016752176320647750108608245591976625307193521351776894575310585014469927925085961342245230358957601592482904228648939208984375 : Int) = (414379385105308718458702645080480158447493951499453837431996948210052768575975458774550336193846224493866782613400160682752713978758936777 : Int) * 2160479528855 * 10341936509829518919155712270167062201275965128495677152162509001509816718292286478743708621702206725522159715074381758204113821018851272129150390625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G008082F00LogY) * q11EdgeS005G008082F00LogP6) = N3.frac (414379385105308718458702645080480158447493951499453837431996948210052768575975458774550336193846224493866782613400160682752713978758936777) (22343542118204802110828842079832477016752176320647750108608245591976625307193521351776894575310585014469927925085961342245230358957601592482904228648939208984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2160479528855 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2160479528855 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4667671794601522777611025 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-38543726697 : Int) * (-38543726697 : Int) * (4667671794601522777611025 : Int) = (1485618867693030529809 : Int) * 2160479528855 * 2160479528855 := by decide +kernel
  have hBridge37 : (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogY) = N3.frac (1485618867693030529809) (4667671794601522777611025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G008082F00LogY ^ 2) = (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogY) := pow_two q11EdgeS005G008082F00LogY
  have hBridge39 : (q11EdgeS005G008082F00LogY ^ 2) = N3.frac (1485618867693030529809) (4667671794601522777611025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4667671794601522777611025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4667671794601522777611025 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4667671794601522777611025 - (1485618867693030529809 : Int) * 1) * (4667671794601522777611025 : Int) = (4666186175733829747081216 : Int) * 1 * 4667671794601522777611025 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G008082F00LogY ^ 2)) = N3.frac (4666186175733829747081216) (4667671794601522777611025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (22343542118204802110828842079832477016752176320647750108608245591976625307193521351776894575310585014469927925085961342245230358957601592482904228648939208984375 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4667671794601522777611025 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (22336430652531425066523078126853809643161131507882241097823718307670018867993954162377008121006200508892911848813580127612878313688607314911903822643200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4666186175733829747081216 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (414379385105308718458702645080480158447493951499453837431996948210052768575975458774550336193846224493866782613400160682752713978758936777 : Int) * 4667671794601522777611025 * (22336430652531425066523078126853809643161131507882241097823718307670018867993954162377008121006200508892911848813580127612878313688607314911903822643200000000000 : Int) = (414379385105308718458702645080480158447493951499453837431996948210052768575975458774550336193846224493866782613400160682752713978758936777 : Int) * 22343542118204802110828842079832477016752176320647750108608245591976625307193521351776894575310585014469927925085961342245230358957601592482904228648939208984375 * (4666186175733829747081216 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G008082F00LogY) * q11EdgeS005G008082F00LogP6) / ((1 : Rat) - (q11EdgeS005G008082F00LogY ^ 2))) = N3.frac (414379385105308718458702645080480158447493951499453837431996948210052768575975458774550336193846224493866782613400160682752713978758936777) (22336430652531425066523078126853809643161131507882241097823718307670018867993954162377008121006200508892911848813580127612878313688607314911903822643200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (22336430652531425066523078126853809643161131507882241097823718307670018867993954162377008121006200508892911848813580127612878313688607314911903822643200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (11168215326265712533261539063426904821580565753941120548911859153835009433996977081188504060503100254446455924406790063806439156844303657455951911321600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (414379385105308718458702645080480158447493951499453837431996948210052768575975458774550336193846224493866782613400160682752713978758936777 : Int) * (11168215326265712533261539063426904821580565753941120548911859153835009433996977081188504060503100254446455924406790063806439156844303657455951911321600000000000 : Int) = (414379385105308718458702645080480158447493951499453837431996948210052768575975458774550336193846224493866782613400160682752713978758936777 : Int) * 1 * 22336430652531425066523078126853809643161131507882241097823718307670018867993954162377008121006200508892911848813580127612878313688607314911903822643200000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G008082F00LogY) * q11EdgeS005G008082F00LogP6) / ((1 : Rat) - (q11EdgeS005G008082F00LogY ^ 2)))) = N3.frac (414379385105308718458702645080480158447493951499453837431996948210052768575975458774550336193846224493866782613400160682752713978758936777) (11168215326265712533261539063426904821580565753941120548911859153835009433996977081188504060503100254446455924406790063806439156844303657455951911321600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G008082F00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G008082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G008082F00LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G008082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((132620987635 : Int) * 1099511627776 - (1060967901079 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G008082F00LogUp - q11EdgeS005G008082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1060967901079 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1060967901079 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1060967901079 : Int) = (1 : Int) * 1099511627776 * (1060967901079 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G008082F00LogUp - q11EdgeS005G008082F00LogDown) / q11EdgeS005G008082F00LogDown) = N3.frac (1) (1060967901079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (52655579508506311396503979614578778662498282491023176750954514434326023412273870548190001418991378087941839826879362259924824105517578125 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (11168215326265712533261539063426904821580565753941120548911859153835009433996977081188504060503100254446455924406790063806439156844303657455951911321600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (24570073717784567573175385939539190607477244658670465207606090138437020754793349578614708933106820559782203033694938140374166145057468046403094204907520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1878988066726607977983478452026866228313456038226571137832595351434063875817378380586159271355612391410101532841361329368033944583136456 : Int) * 11168215326265712533261539063426904821580565753941120548911859153835009433996977081188504060503100254446455924406790063806439156844303657455951911321600000000000 - (414379385105308718458702645080480158447493951499453837431996948210052768575975458774550336193846224493866782613400160682752713978758936777 : Int) * 52655579508506311396503979614578778662498282491023176750954514434326023412273870548190001418991378087941839826879362259924824105517578125) * (24570073717784567573175385939539190607477244658670465207606090138437020754793349578614708933106820559782203033694938140374166145057468046403094204907520000000000 : Int) = (-876770814132853298929493762320954647110746665772078997332045343251768804245591900233062107622349868190782353488789051728565772991901429382752565052375333901959 : Int) * 52655579508506311396503979614578778662498282491023176750954514434326023412273870548190001418991378087941839826879362259924824105517578125 * 11168215326265712533261539063426904821580565753941120548911859153835009433996977081188504060503100254446455924406790063806439156844303657455951911321600000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G008082F00LogY) * q11EdgeS005G008082F00LogP6) / ((1 : Rat) - (q11EdgeS005G008082F00LogY ^ 2))))) = N3.frac (-876770814132853298929493762320954647110746665772078997332045343251768804245591900233062107622349868190782353488789051728565772991901429382752565052375333901959) (24570073717784567573175385939539190607477244658670465207606090138437020754793349578614708933106820559782203033694938140374166145057468046403094204907520000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G008082F00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (24570073717784567573175385939539190607477244658670465207606090138437020754793349578614708933106820559782203033694938140374166145057468046403094204907520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1199710630751199588533954391579062041380724836849143808965141120040870154042644022393296334624356472645615382504635651385457331301634181953276084224000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-876770814132853298929493762320954647110746665772078997332045343251768804245591900233062107622349868190782353488789051728565772991901429382752565052375333901959 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 24570073717784567573175385939539190607477244658670465207606090138437020754793349578614708933106820559782203033694938140374166145057468046403094204907520000000000) * (1199710630751199588533954391579062041380724836849143808965141120040870154042644022393296334624356472645615382504635651385457331301634181953276084224000000000000000000000 : Int) = (1620341007477144506025839331421093692834338774955375191744150141715807756453554271910630445838270130415972349971585903344017845273495238462949966735309871124586072877941 : Int) * 24570073717784567573175385939539190607477244658670465207606090138437020754793349578614708933106820559782203033694938140374166145057468046403094204907520000000000 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G008082F00LogY) * q11EdgeS005G008082F00LogP6) / ((1 : Rat) - (q11EdgeS005G008082F00LogY ^ 2))))) + ((q11EdgeS005G008082F00LogK : Rat) * L2.lo)) = N3.frac (1620341007477144506025839331421093692834338774955375191744150141715807756453554271910630445838270130415972349971585903344017845273495238462949966735309871124586072877941) (1199710630751199588533954391579062041380724836849143808965141120040870154042644022393296334624356472645615382504635651385457331301634181953276084224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (52655579508506311396503979614578778662498282491023176750954514434326023412273870548190001418991378087941839826879362259924824105517578125 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (11168215326265712533261539063426904821580565753941120548911859153835009433996977081188504060503100254446455924406790063806439156844303657455951911321600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (122850368588922837865876929697695953037386223293352326038030450692185103773966747893073544665534102798911015168474690701870830725287340232015471024537600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1878988066726607977983478452026866228313456038226571137832595351434063875817378380586159271355612391410101532841361329368033944583136456 : Int) * 11168215326265712533261539063426904821580565753941120548911859153835009433996977081188504060503100254446455924406790063806439156844303657455951911321600000000000 + (414379385105308718458702645080480158447493951499453837431996948210052768575975458774550336193846224493866782613400160682752713978758936777 : Int) * 52655579508506311396503979614578778662498282491023176750954514434326023412273870548190001418991378087941839826879362259924824105517578125) * (122850368588922837865876929697695953037386223293352326038030450692185103773966747893073544665534102798911015168474690701870830725287340232015471024537600000000000 : Int) = (-4383854070664266494638352465132456443747641870668624423174381849325856036804455568304689377203077880860871660047680641703963795742012343378742265554343972900701 : Int) * 52655579508506311396503979614578778662498282491023176750954514434326023412273870548190001418991378087941839826879362259924824105517578125 * 11168215326265712533261539063426904821580565753941120548911859153835009433996977081188504060503100254446455924406790063806439156844303657455951911321600000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082F00LogY) * q11EdgeS005G008082F00LogP6) / ((1 : Rat) - (q11EdgeS005G008082F00LogY ^ 2))))) = N3.frac (-4383854070664266494638352465132456443747641870668624423174381849325856036804455568304689377203077880860871660047680641703963795742012343378742265554343972900701) (122850368588922837865876929697695953037386223293352326038030450692185103773966747893073544665534102798911015168474690701870830725287340232015471024537600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (122850368588922837865876929697695953037386223293352326038030450692185103773966747893073544665534102798911015168474690701870830725287340232015471024537600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1060967901079 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (122850368588922837865876929697695953037386223293352326038030450692185103773966747893073544665534102798911015168474690701870830725287340232015471024537600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-4383854070664266494638352465132456443747641870668624423174381849325856036804455568304689377203077880860871660047680641703963795742012343378742265554343972900701 : Int) * 1060967901079 + (1 : Int) * 122850368588922837865876929697695953037386223293352326038030450692185103773966747893073544665534102798911015168474690701870830725287340232015471024537600000000000) * (122850368588922837865876929697695953037386223293352326038030450692185103773966747893073544665534102798911015168474690701870830725287340232015471024537600000000000 : Int) = (-4383854070548475650764579736168577182984267002613045417757363502971486922549612580601676718515173293039425740204515860132627008468430892651446034539943972900701 : Int) * 122850368588922837865876929697695953037386223293352326038030450692185103773966747893073544665534102798911015168474690701870830725287340232015471024537600000000000 * 1060967901079 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082F00LogY) * q11EdgeS005G008082F00LogP6) / ((1 : Rat) - (q11EdgeS005G008082F00LogY ^ 2))))) + ((q11EdgeS005G008082F00LogUp - q11EdgeS005G008082F00LogDown) / q11EdgeS005G008082F00LogDown)) = N3.frac (-4383854070548475650764579736168577182984267002613045417757363502971486922549612580601676718515173293039425740204515860132627008468430892651446034539943972900701) (122850368588922837865876929697695953037386223293352326038030450692185103773966747893073544665534102798911015168474690701870830725287340232015471024537600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G008082F00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (122850368588922837865876929697695953037386223293352326038030450692185103773966747893073544665534102798911015168474690701870830725287340232015471024537600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (1199710630751199588533954391579062041380724836849143808965141120040870154042644022393296334624356472645615382504635651385457331301634181953276084224000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-4383854070548475650764579736168577182984267002613045417757363502971486922549612580601676718515173293039425740204515860132627008468430892651446034539943972900701 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 122850368588922837865876929697695953037386223293352326038030450692185103773966747893073544665534102798911015168474690701870830725287340232015471024537600000000000) * (1199710630751199588533954391579062041380724836849143808965141120040870154042644022393296334624356472645615382504635651385457331301634181953276084224000000000000000000000 : Int) = (1620341007478275275988032591309902694087280378330792588960728614956765390738265285796841422665853231428673845250594669009135266043300176311251318807307013478815808640139 : Int) * 122850368588922837865876929697695953037386223293352326038030450692185103773966747893073544665534102798911015168474690701870830725287340232015471024537600000000000 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082F00LogY) * q11EdgeS005G008082F00LogP6) / ((1 : Rat) - (q11EdgeS005G008082F00LogY ^ 2))))) + ((q11EdgeS005G008082F00LogUp - q11EdgeS005G008082F00LogDown) / q11EdgeS005G008082F00LogDown)) + ((q11EdgeS005G008082F00LogK : Rat) * L2.hi)) = N3.frac (1620341007478275275988032591309902694087280378330792588960728614956765390738265285796841422665853231428673845250594669009135266043300176311251318807307013478815808640139) (1199710630751199588533954391579062041380724836849143808965141120040870154042644022393296334624356472645615382504635651385457331301634181953276084224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1199710630751199588533954391579062041380724836849143808965141120040870154042644022393296334624356472645615382504635651385457331301634181953276084224000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1485011246060 : Int) * 1199710630751199588533954391579062041380724836849143808965141120040870154042644022393296334624356472645615382504635651385457331301634181953276084224000000000000000000000 ≤ (1620341007477144506025839331421093692834338774955375191744150141715807756453554271910630445838270130415972349971585903344017845273495238462949966735309871124586072877941 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (1620341007477144506025839331421093692834338774955375191744150141715807756453554271910630445838270130415972349971585903344017845273495238462949966735309871124586072877941 : Int) * 1099511627776 < ((1485011246060 : Int)+1) * 1199710630751199588533954391579062041380724836849143808965141120040870154042644022393296334624356472645615382504635651385457331301634181953276084224000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G008082F00LogY) * q11EdgeS005G008082F00LogP6) / ((1 : Rat) - (q11EdgeS005G008082F00LogY ^ 2))))) + ((q11EdgeS005G008082F00LogK : Rat) * L2.lo))) = N3.frac (1485011246060) 1099511627776 := root129_rdn_cert (1485011246060 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1199710630751199588533954391579062041380724836849143808965141120040870154042644022393296334624356472645615382504635651385457331301634181953276084224000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1485011246062 : Int)-1) * 1199710630751199588533954391579062041380724836849143808965141120040870154042644022393296334624356472645615382504635651385457331301634181953276084224000000000000000000000 < (1620341007478275275988032591309902694087280378330792588960728614956765390738265285796841422665853231428673845250594669009135266043300176311251318807307013478815808640139 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (1620341007478275275988032591309902694087280378330792588960728614956765390738265285796841422665853231428673845250594669009135266043300176311251318807307013478815808640139 : Int) * 1099511627776 ≤ (1485011246062 : Int) * 1199710630751199588533954391579062041380724836849143808965141120040870154042644022393296334624356472645615382504635651385457331301634181953276084224000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082F00LogY) * q11EdgeS005G008082F00LogP6) / ((1 : Rat) - (q11EdgeS005G008082F00LogY ^ 2))))) + ((q11EdgeS005G008082F00LogUp - q11EdgeS005G008082F00LogDown) / q11EdgeS005G008082F00LogDown)) + ((q11EdgeS005G008082F00LogK : Rat) * L2.hi))) = N3.frac (1485011246062) 1099511627776 := root129_rup_cert (1485011246062 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G008082F00LogPositive.lo = N3.frac (371252811515) (274877906944) := by simp only [q11EdgeS005G008082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G008082F00LogPositive.hi = N3.frac (742505623031) (549755813888) := by simp only [q11EdgeS005G008082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1485011246060 : Int) * 274877906944 = (371252811515 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G008082F00LogY) * q11EdgeS005G008082F00LogP6) / ((1 : Rat) - (q11EdgeS005G008082F00LogY ^ 2))))) + ((q11EdgeS005G008082F00LogK : Rat) * L2.lo))) = q11EdgeS005G008082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1485011246062 : Int) * 549755813888 = (742505623031 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G008082F00LogY * q11EdgeS005G008082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082F00LogY) * q11EdgeS005G008082F00LogP6) / ((1 : Rat) - (q11EdgeS005G008082F00LogY ^ 2))))) + ((q11EdgeS005G008082F00LogUp - q11EdgeS005G008082F00LogDown) / q11EdgeS005G008082F00LogDown)) + ((q11EdgeS005G008082F00LogK : Rat) * L2.hi))) = q11EdgeS005G008082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G008082F00LogValue : QI := ⟨((371252811515 : Rat) / 274877906944), ((742505623031 : Rat) / 549755813888)⟩
theorem q11EdgeS005G008082F00LogValue_exact : logI q11EdgeS005G008082F00LogArgument = q11EdgeS005G008082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G008082F00LogArgument q11EdgeS005G008082F00LogK q11EdgeS005G008082F00LogPositive q11EdgeS005G008082F00LogValue q11EdgeS005G008082F00LogK_exact q11EdgeS005G008082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082F00LogArgument = N3.frac (25352721757120489785125738766235060452369481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (6568439143957869066222210014274762025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 6568439143957869066222210014274762025000000 < (25352721757120489785125738766235060452369481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G008082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082F00LogPositive.lo = N3.frac (371252811515) (274877906944) := by simp only [q11EdgeS005G008082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G008082F00LogPositive.hi = N3.frac (742505623031) (549755813888) := by simp only [q11EdgeS005G008082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G008082F00LogValue.lo = N3.frac (371252811515) (274877906944) := by simp only [q11EdgeS005G008082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G008082F00LogValue.hi = N3.frac (742505623031) (549755813888) := by simp only [q11EdgeS005G008082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (371252811515 : Int) * 274877906944 = (371252811515 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G008082F00LogPositive.lo = q11EdgeS005G008082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (742505623031 : Int) * 549755813888 = (742505623031 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G008082F00LogPositive.hi = q11EdgeS005G008082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G008082F00AtanMagnitude : Rat := ((4092251241712609462941 : Rat) / 2933632821575000000000)
def q11EdgeS005G008082F00AtanReduced : Rat := ((2933632821575000000000 : Rat) / 4092251241712609462941)
def q11EdgeS005G008082F00AtanRatio : Rat := ((-542222438837828388823 : Rat) / 25169903431575437851764)
def q11EdgeS005G008082F00AtanDown : Rat := ((-11843110125 : Rat) / 549755813888)
def q11EdgeS005G008082F00AtanUp : Rat := ((-23686220249 : Rat) / 1099511627776)
def q11EdgeS005G008082F00AtanIndex : Nat := 3
theorem q11EdgeS005G008082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G008082F00AtanArgument = q11EdgeS005G008082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G008082F00AtanArgument = N3.frac (4092251241712609462941) (2933632821575000000000) := by simp only [q11EdgeS005G008082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 2933632821575000000000 ≤ (4092251241712609462941 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G008082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G008082F00AtanMagnitude = N3.frac (4092251241712609462941) (2933632821575000000000) := by simp only [q11EdgeS005G008082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4092251241712609462941 : Int) * 2933632821575000000000 = (4092251241712609462941 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G008082F00AtanArgument = q11EdgeS005G008082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G008082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G008082F00AtanMagnitude = q11EdgeS005G008082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G008082F00AtanMagnitude = N3.frac (4092251241712609462941) (2933632821575000000000) := by simp only [q11EdgeS005G008082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 2933632821575000000000 < (4092251241712609462941 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G008082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4092251241712609462941 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4092251241712609462941 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 2933632821575000000000 * (4092251241712609462941 : Int) = (2933632821575000000000 : Int) * 1 * (4092251241712609462941 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G008082F00AtanMagnitude) = N3.frac (2933632821575000000000) (4092251241712609462941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G008082F00AtanReduced = N3.frac (2933632821575000000000) (4092251241712609462941) := by simp only [q11EdgeS005G008082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (4092251241712609462941 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4092251241712609462941 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2933632821575000000000 : Int) * 4092251241712609462941 = (2933632821575000000000 : Int) * 4092251241712609462941 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G008082F00AtanMagnitude) = q11EdgeS005G008082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G008082F00AtanIndex_exact : atIdx q11EdgeS005G008082F00AtanReduced = q11EdgeS005G008082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G008082F00AtanReduced = N3.frac (2933632821575000000000) (4092251241712609462941) := by simp only [q11EdgeS005G008082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (4092251241712609462941 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 4092251241712609462941 ≤ (2933632821575000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G008082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (4092251241712609462941 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 4092251241712609462941 ≤ (2933632821575000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G008082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (4092251241712609462941 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 4092251241712609462941 ≤ (2933632821575000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G008082F00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G008082F00AtanIndex]
theorem q11EdgeS005G008082F00AtanRatio_exact : (q11EdgeS005G008082F00AtanReduced - (q11EdgeS005G008082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G008082F00AtanReduced * ((q11EdgeS005G008082F00AtanIndex : Rat) / 4)) = q11EdgeS005G008082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G008082F00AtanReduced = N3.frac (2933632821575000000000) (4092251241712609462941) := by simp only [q11EdgeS005G008082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G008082F00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G008082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G008082F00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G008082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4092251241712609462941 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16369004966850437851764 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((2933632821575000000000 : Int) * 4 - (3 : Int) * 4092251241712609462941) * (16369004966850437851764 : Int) = (-542222438837828388823 : Int) * 4092251241712609462941 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G008082F00AtanReduced - ((q11EdgeS005G008082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-542222438837828388823) (16369004966850437851764) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4092251241712609462941 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1364083747237536487647 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2933632821575000000000 : Int) * (3 : Int) * (1364083747237536487647 : Int) = (733408205393750000000 : Int) * 4092251241712609462941 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082F00AtanReduced * ((q11EdgeS005G008082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (733408205393750000000) (1364083747237536487647) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1364083747237536487647 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1364083747237536487647 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1364083747237536487647 + (733408205393750000000 : Int) * 1) * (1364083747237536487647 : Int) = (2097491952631286487647 : Int) * 1 * 1364083747237536487647 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G008082F00AtanReduced * ((q11EdgeS005G008082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2097491952631286487647) (1364083747237536487647) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (16369004966850437851764 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1364083747237536487647 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (25169903431575437851764 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2097491952631286487647 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-542222438837828388823 : Int) * 1364083747237536487647 * (25169903431575437851764 : Int) = (-542222438837828388823 : Int) * 16369004966850437851764 * (2097491952631286487647 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G008082F00AtanReduced - ((q11EdgeS005G008082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G008082F00AtanReduced * ((q11EdgeS005G008082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-542222438837828388823) (25169903431575437851764) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G008082F00AtanRatio = N3.frac (-542222438837828388823) (25169903431575437851764) := by simp only [q11EdgeS005G008082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (25169903431575437851764 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (25169903431575437851764 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-542222438837828388823 : Int) * 25169903431575437851764 = (-542222438837828388823 : Int) * 25169903431575437851764 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G008082F00AtanReduced - ((q11EdgeS005G008082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G008082F00AtanReduced * ((q11EdgeS005G008082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G008082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G008082F00AtanDown_exact : rdn q11EdgeS005G008082F00AtanRatio = q11EdgeS005G008082F00AtanDown := by
  have hBridge1 : q11EdgeS005G008082F00AtanRatio = N3.frac (-542222438837828388823) (25169903431575437851764) := by simp only [q11EdgeS005G008082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (25169903431575437851764 : Nat) := by decide +kernel
  have hInt3 : (-23686220250 : Int) * 25169903431575437851764 ≤ (-542222438837828388823 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-542222438837828388823 : Int) * 1099511627776 < ((-23686220250 : Int)+1) * 25169903431575437851764 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G008082F00AtanRatio) = N3.frac (-23686220250) 1099511627776 := root129_rdn_cert (-23686220250 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G008082F00AtanDown = N3.frac (-11843110125) (549755813888) := by simp only [q11EdgeS005G008082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-23686220250 : Int) * 549755813888 = (-11843110125 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G008082F00AtanRatio) = q11EdgeS005G008082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G008082F00AtanUp_exact : rup q11EdgeS005G008082F00AtanRatio = q11EdgeS005G008082F00AtanUp := by
  have hBridge1 : q11EdgeS005G008082F00AtanRatio = N3.frac (-542222438837828388823) (25169903431575437851764) := by simp only [q11EdgeS005G008082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (25169903431575437851764 : Nat) := by decide +kernel
  have hInt3 : ((-23686220249 : Int)-1) * 25169903431575437851764 < (-542222438837828388823 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-542222438837828388823 : Int) * 1099511627776 ≤ (-23686220249 : Int) * 25169903431575437851764 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G008082F00AtanRatio) = N3.frac (-23686220249) 1099511627776 := root129_rup_cert (-23686220249 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G008082F00AtanUp = N3.frac (-23686220249) (1099511627776) := by simp only [q11EdgeS005G008082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-23686220249 : Int) * 1099511627776 = (-23686220249 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G008082F00AtanRatio) = q11EdgeS005G008082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G008082F00AtanH0 : Rat := ((2521338411461701856987729943795701984331466329597916604890042358748766985930886854285217251994997480228681256551089349 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G008082F00AtanH1 : Rat := ((8341376847758742281346675266816107631726299963657032759726320511508592668928480923875962067721 : Rat) / (3 * 2 ^ 312))
def q11EdgeS005G008082F00AtanH2 : Rat := ((27597837388430365035637638136332357609209270609710733388062249676212809 : Rat) / (5 * 2 ^ 234))
def q11EdgeS005G008082F00AtanH3 : Rat := ((91310894261472714663931664835459915237447237061 : Rat) / (7 * 2 ^ 156))
def q11EdgeS005G008082F00AtanH4 : Rat := ((302116697329394030254669 : Rat) / (9 * 2 ^ 78))
def q11EdgeS005G008082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G008082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G008082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G008082F00AtanP1 : Rat := ((140259257432877515625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G008082F00AtanP2 : Rat := ((19672659295622206614519724783672119140625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G008082F00AtanP3 : Rat := ((2759272584533965934079025247876077679194268513797760009765625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G008082F00AtanP4 : Rat := ((387013523761630814502471032523850455080318774042898773225974693357944488525390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G008082F00AtanP5 : Rat := ((54282229459287635829633063366092980591130345124601918799622461718608320987724513746798038482666015625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G008082F00AtanP6 : Rat := ((7613585195760752181673530930573416675899892298370085259695888038251499592453584240430912639261237927712500095367431640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G008082F00AtanH6_exact : hsum (-q11EdgeS005G008082F00AtanDown ^ 2) 6 0 = q11EdgeS005G008082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G008082F00AtanDown = N3.frac (-11843110125) (549755813888) := by simp only [q11EdgeS005G008082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11843110125 : Int) * (-11843110125 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140259257432877515625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G008082F00AtanDown * q11EdgeS005G008082F00AtanDown) = N3.frac (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F00AtanDown ^ 2) = (q11EdgeS005G008082F00AtanDown * q11EdgeS005G008082F00AtanDown) := pow_two q11EdgeS005G008082F00AtanDown
  have hBridge8 : (q11EdgeS005G008082F00AtanDown ^ 2) = N3.frac (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082F00AtanDown ^ 2)) = N3.frac (-140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G008082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G008082F00AtanH5_exact : hsum (-q11EdgeS005G008082F00AtanDown ^ 2) 5 1 = q11EdgeS005G008082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G008082F00AtanDown = N3.frac (-11843110125) (549755813888) := by simp only [q11EdgeS005G008082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11843110125 : Int) * (-11843110125 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140259257432877515625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G008082F00AtanDown * q11EdgeS005G008082F00AtanDown) = N3.frac (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F00AtanDown ^ 2) = (q11EdgeS005G008082F00AtanDown * q11EdgeS005G008082F00AtanDown) := pow_two q11EdgeS005G008082F00AtanDown
  have hBridge8 : (q11EdgeS005G008082F00AtanDown ^ 2) = N3.frac (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082F00AtanDown ^ 2)) = N3.frac (-140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-140259257432877515625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G008082F00AtanDown ^ 2)) * q11EdgeS005G008082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G008082F00AtanDown ^ 2)) * q11EdgeS005G008082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G008082F00AtanDown ^ 2)) * q11EdgeS005G008082F00AtanH6)) = q11EdgeS005G008082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082F00AtanDown ^ 2) 5 0 q11EdgeS005G008082F00AtanH6 q11EdgeS005G008082F00AtanH5 q11EdgeS005G008082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6a773eebc346f966 : q11EdgeS005G008082F00AtanH4 = N3.frac (302116697329394030254669) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G008082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F00AtanH4_exact : hsum (-q11EdgeS005G008082F00AtanDown ^ 2) 4 2 = q11EdgeS005G008082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G008082F00AtanDown = N3.frac (-11843110125) (549755813888) := by simp only [q11EdgeS005G008082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11843110125 : Int) * (-11843110125 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140259257432877515625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G008082F00AtanDown * q11EdgeS005G008082F00AtanDown) = N3.frac (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F00AtanDown ^ 2) = (q11EdgeS005G008082F00AtanDown * q11EdgeS005G008082F00AtanDown) := pow_two q11EdgeS005G008082F00AtanDown
  have hBridge8 : (q11EdgeS005G008082F00AtanDown ^ 2) = N3.frac (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082F00AtanDown ^ 2)) = N3.frac (-140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082F00AtanH4 = N3.frac (302116697329394030254669) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6a773eebc346f966
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-140259257432877515625 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-12750841584807046875 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G008082F00AtanDown ^ 2)) * q11EdgeS005G008082F00AtanH5) = N3.frac (-12750841584807046875) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-12750841584807046875 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (302116697329394030254669 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G008082F00AtanDown ^ 2)) * q11EdgeS005G008082F00AtanH5)) = N3.frac (302116697329394030254669) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (302116697329394030254669 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (302116697329394030254669 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G008082F00AtanDown ^ 2)) * q11EdgeS005G008082F00AtanH5)) = q11EdgeS005G008082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082F00AtanDown ^ 2) 4 1 q11EdgeS005G008082F00AtanH5 q11EdgeS005G008082F00AtanH4 q11EdgeS005G008082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9854a8362eed7d10 : q11EdgeS005G008082F00AtanH3 = N3.frac (91310894261472714663931664835459915237447237061) (((7 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G008082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F00AtanH3_exact : hsum (-q11EdgeS005G008082F00AtanDown ^ 2) 3 3 = q11EdgeS005G008082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G008082F00AtanDown = N3.frac (-11843110125) (549755813888) := by simp only [q11EdgeS005G008082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11843110125 : Int) * (-11843110125 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140259257432877515625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G008082F00AtanDown * q11EdgeS005G008082F00AtanDown) = N3.frac (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F00AtanDown ^ 2) = (q11EdgeS005G008082F00AtanDown * q11EdgeS005G008082F00AtanDown) := pow_two q11EdgeS005G008082F00AtanDown
  have hBridge8 : (q11EdgeS005G008082F00AtanDown ^ 2) = N3.frac (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082F00AtanDown ^ 2)) = N3.frac (-140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082F00AtanH3 = N3.frac (91310894261472714663931664835459915237447237061) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9854a8362eed7d10
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082F00AtanH4 = N3.frac (302116697329394030254669) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6a773eebc346f966
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-140259257432877515625 : Int) * (302116697329394030254669 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (-4708295958388246256948172758253355864078125 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082F00AtanDown ^ 2)) * q11EdgeS005G008082F00AtanH4) = N3.frac (-4708295958388246256948172758253355864078125) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 156 : Nat) : Int) + (-4708295958388246256948172758253355864078125 : Int) * 7) * (((7 * 2 ^ 156 : Nat) : Int) : Int) = (91310894261472714663931664835459915237447237061 : Int) * 7 * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G008082F00AtanDown ^ 2)) * q11EdgeS005G008082F00AtanH4)) = N3.frac (91310894261472714663931664835459915237447237061) (((7 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (91310894261472714663931664835459915237447237061 : Int) * ((7 * 2 ^ 156 : Nat) : Int) = (91310894261472714663931664835459915237447237061 : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G008082F00AtanDown ^ 2)) * q11EdgeS005G008082F00AtanH4)) = q11EdgeS005G008082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082F00AtanDown ^ 2) 3 2 q11EdgeS005G008082F00AtanH4 q11EdgeS005G008082F00AtanH3 q11EdgeS005G008082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fc6f3ac956ffdeb3 : q11EdgeS005G008082F00AtanH2 = N3.frac (27597837388430365035637638136332357609209270609710733388062249676212809) (((5 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G008082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F00AtanH2_exact : hsum (-q11EdgeS005G008082F00AtanDown ^ 2) 2 4 = q11EdgeS005G008082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G008082F00AtanDown = N3.frac (-11843110125) (549755813888) := by simp only [q11EdgeS005G008082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11843110125 : Int) * (-11843110125 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140259257432877515625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G008082F00AtanDown * q11EdgeS005G008082F00AtanDown) = N3.frac (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F00AtanDown ^ 2) = (q11EdgeS005G008082F00AtanDown * q11EdgeS005G008082F00AtanDown) := pow_two q11EdgeS005G008082F00AtanDown
  have hBridge8 : (q11EdgeS005G008082F00AtanDown ^ 2) = N3.frac (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082F00AtanDown ^ 2)) = N3.frac (-140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082F00AtanH2 = N3.frac (27597837388430365035637638136332357609209270609710733388062249676212809) (((5 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fc6f3ac956ffdeb3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082F00AtanH3 = N3.frac (91310894261472714663931664835459915237447237061) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9854a8362eed7d10
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-140259257432877515625 : Int) * (91310894261472714663931664835459915237447237061 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (-1829599746378022820277062555148840119033055794162566517569443796875 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082F00AtanDown ^ 2)) * q11EdgeS005G008082F00AtanH3) = N3.frac (-1829599746378022820277062555148840119033055794162566517569443796875) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((5 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 234 : Nat) : Int) + (-1829599746378022820277062555148840119033055794162566517569443796875 : Int) * 5) * (((5 * 2 ^ 234 : Nat) : Int) : Int) = (27597837388430365035637638136332357609209270609710733388062249676212809 : Int) * 5 * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G008082F00AtanDown ^ 2)) * q11EdgeS005G008082F00AtanH3)) = N3.frac (27597837388430365035637638136332357609209270609710733388062249676212809) (((5 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((5 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt31 : (((5 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt32 : (27597837388430365035637638136332357609209270609710733388062249676212809 : Int) * ((5 * 2 ^ 234 : Nat) : Int) = (27597837388430365035637638136332357609209270609710733388062249676212809 : Int) * ((5 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G008082F00AtanDown ^ 2)) * q11EdgeS005G008082F00AtanH3)) = q11EdgeS005G008082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082F00AtanDown ^ 2) 2 3 q11EdgeS005G008082F00AtanH3 q11EdgeS005G008082F00AtanH2 q11EdgeS005G008082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_93ee3bcf1864efb4 : q11EdgeS005G008082F00AtanH1 = N3.frac (8341376847758742281346675266816107631726299963657032759726320511508592668928480923875962067721) (((3 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G008082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F00AtanH1_exact : hsum (-q11EdgeS005G008082F00AtanDown ^ 2) 1 5 = q11EdgeS005G008082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G008082F00AtanDown = N3.frac (-11843110125) (549755813888) := by simp only [q11EdgeS005G008082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11843110125 : Int) * (-11843110125 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140259257432877515625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G008082F00AtanDown * q11EdgeS005G008082F00AtanDown) = N3.frac (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F00AtanDown ^ 2) = (q11EdgeS005G008082F00AtanDown * q11EdgeS005G008082F00AtanDown) := pow_two q11EdgeS005G008082F00AtanDown
  have hBridge8 : (q11EdgeS005G008082F00AtanDown ^ 2) = N3.frac (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082F00AtanDown ^ 2)) = N3.frac (-140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082F00AtanH1 = N3.frac (8341376847758742281346675266816107631726299963657032759726320511508592668928480923875962067721) (((3 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_93ee3bcf1864efb4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082F00AtanH2 = N3.frac (27597837388430365035637638136332357609209270609710733388062249676212809) (((5 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fc6f3ac956ffdeb3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((5 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt22 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-140259257432877515625 : Int) * (27597837388430365035637638136332357609209270609710733388062249676212809 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (-774170435770909336292757636235105313504858932880707626436923015651044967382074883744528125 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((5 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082F00AtanDown ^ 2)) * q11EdgeS005G008082F00AtanH2) = N3.frac (-774170435770909336292757636235105313504858932880707626436923015651044967382074883744528125) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((3 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 2)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 312 : Nat) : Int) + (-774170435770909336292757636235105313504858932880707626436923015651044967382074883744528125 : Int) * 3) * (((3 * 2 ^ 312 : Nat) : Int) : Int) = (8341376847758742281346675266816107631726299963657032759726320511508592668928480923875962067721 : Int) * 3 * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G008082F00AtanDown ^ 2)) * q11EdgeS005G008082F00AtanH2)) = N3.frac (8341376847758742281346675266816107631726299963657032759726320511508592668928480923875962067721) (((3 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 2)
  have hInt31 : (((3 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 2)
  have hInt32 : (8341376847758742281346675266816107631726299963657032759726320511508592668928480923875962067721 : Int) * ((3 * 2 ^ 312 : Nat) : Int) = (8341376847758742281346675266816107631726299963657032759726320511508592668928480923875962067721 : Int) * ((3 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G008082F00AtanDown ^ 2)) * q11EdgeS005G008082F00AtanH2)) = q11EdgeS005G008082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082F00AtanDown ^ 2) 1 4 q11EdgeS005G008082F00AtanH2 q11EdgeS005G008082F00AtanH1 q11EdgeS005G008082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_270bac363a7993e5 : q11EdgeS005G008082F00AtanH0 = N3.frac (2521338411461701856987729943795701984331466329597916604890042358748766985930886854285217251994997480228681256551089349) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G008082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F00AtanH0_exact : hsum (-q11EdgeS005G008082F00AtanDown ^ 2) 0 6 = q11EdgeS005G008082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G008082F00AtanDown = N3.frac (-11843110125) (549755813888) := by simp only [q11EdgeS005G008082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11843110125 : Int) * (-11843110125 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140259257432877515625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G008082F00AtanDown * q11EdgeS005G008082F00AtanDown) = N3.frac (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F00AtanDown ^ 2) = (q11EdgeS005G008082F00AtanDown * q11EdgeS005G008082F00AtanDown) := pow_two q11EdgeS005G008082F00AtanDown
  have hBridge8 : (q11EdgeS005G008082F00AtanDown ^ 2) = N3.frac (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082F00AtanDown ^ 2)) = N3.frac (-140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082F00AtanH0 = N3.frac (2521338411461701856987729943795701984331466329597916604890042358748766985930886854285217251994997480228681256551089349) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_270bac363a7993e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082F00AtanH1 = N3.frac (8341376847758742281346675266816107631726299963657032759726320511508592668928480923875962067721) (((3 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_93ee3bcf1864efb4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 2)
  have hInt22 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-140259257432877515625 : Int) * (8341376847758742281346675266816107631726299963657032759726320511508592668928480923875962067721 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (-389985107544812598128622613489299193636983711871981858648419122959207444934624845295788317637120782942934828546875 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082F00AtanDown ^ 2)) * q11EdgeS005G008082F00AtanH1) = N3.frac (-389985107544812598128622613489299193636983711871981858648419122959207444934624845295788317637120782942934828546875) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 390 : Nat) : Int) + (-389985107544812598128622613489299193636983711871981858648419122959207444934624845295788317637120782942934828546875 : Int) * 1) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2521338411461701856987729943795701984331466329597916604890042358748766985930886854285217251994997480228681256551089349 : Int) * 1 * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G008082F00AtanDown ^ 2)) * q11EdgeS005G008082F00AtanH1)) = N3.frac (2521338411461701856987729943795701984331466329597916604890042358748766985930886854285217251994997480228681256551089349) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (2521338411461701856987729943795701984331466329597916604890042358748766985930886854285217251994997480228681256551089349 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2521338411461701856987729943795701984331466329597916604890042358748766985930886854285217251994997480228681256551089349 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G008082F00AtanDown ^ 2)) * q11EdgeS005G008082F00AtanH1)) = q11EdgeS005G008082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082F00AtanDown ^ 2) 0 5 q11EdgeS005G008082F00AtanH1 q11EdgeS005G008082F00AtanH0 q11EdgeS005G008082F00AtanH1_exact hBridge33
theorem q11EdgeS005G008082F00AtanP0_exact : (q11EdgeS005G008082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G008082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G008082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G008082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3592998cb23cf28e : q11EdgeS005G008082F00AtanP1 = N3.frac (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G008082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F00AtanP1_exact : (q11EdgeS005G008082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G008082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G008082F00AtanP1 = N3.frac (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3592998cb23cf28e
  have hBridge2 : q11EdgeS005G008082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082F00AtanDown = N3.frac (-11843110125) (549755813888) := by simp only [q11EdgeS005G008082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11843110125 : Int) * (-11843110125 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140259257432877515625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G008082F00AtanDown * q11EdgeS005G008082F00AtanDown) = N3.frac (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F00AtanDown ^ 2) = (q11EdgeS005G008082F00AtanDown * q11EdgeS005G008082F00AtanDown) := pow_two q11EdgeS005G008082F00AtanDown
  have hBridge10 : (q11EdgeS005G008082F00AtanDown ^ 2) = N3.frac (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (140259257432877515625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140259257432877515625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082F00AtanP0 * (q11EdgeS005G008082F00AtanDown ^ 2)) = N3.frac (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (140259257432877515625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (140259257432877515625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082F00AtanP0 * (q11EdgeS005G008082F00AtanDown ^ 2)) = q11EdgeS005G008082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F00AtanDown ^ 2) 0 q11EdgeS005G008082F00AtanP0 q11EdgeS005G008082F00AtanP1 q11EdgeS005G008082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_178bccb9e577864a : q11EdgeS005G008082F00AtanP2 = N3.frac (19672659295622206614519724783672119140625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G008082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F00AtanP2_exact : (q11EdgeS005G008082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G008082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G008082F00AtanP2 = N3.frac (19672659295622206614519724783672119140625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_178bccb9e577864a
  have hBridge2 : q11EdgeS005G008082F00AtanP1 = N3.frac (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3592998cb23cf28e
  have hBridge3 : q11EdgeS005G008082F00AtanDown = N3.frac (-11843110125) (549755813888) := by simp only [q11EdgeS005G008082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11843110125 : Int) * (-11843110125 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140259257432877515625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G008082F00AtanDown * q11EdgeS005G008082F00AtanDown) = N3.frac (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F00AtanDown ^ 2) = (q11EdgeS005G008082F00AtanDown * q11EdgeS005G008082F00AtanDown) := pow_two q11EdgeS005G008082F00AtanDown
  have hBridge10 : (q11EdgeS005G008082F00AtanDown ^ 2) = N3.frac (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (140259257432877515625 : Int) * (140259257432877515625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (19672659295622206614519724783672119140625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082F00AtanP1 * (q11EdgeS005G008082F00AtanDown ^ 2)) = N3.frac (19672659295622206614519724783672119140625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19672659295622206614519724783672119140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (19672659295622206614519724783672119140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082F00AtanP1 * (q11EdgeS005G008082F00AtanDown ^ 2)) = q11EdgeS005G008082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F00AtanDown ^ 2) 1 q11EdgeS005G008082F00AtanP1 q11EdgeS005G008082F00AtanP2 q11EdgeS005G008082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6bc7951f3bf581c1 : q11EdgeS005G008082F00AtanP3 = N3.frac (2759272584533965934079025247876077679194268513797760009765625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G008082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F00AtanP3_exact : (q11EdgeS005G008082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G008082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G008082F00AtanP3 = N3.frac (2759272584533965934079025247876077679194268513797760009765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6bc7951f3bf581c1
  have hBridge2 : q11EdgeS005G008082F00AtanP2 = N3.frac (19672659295622206614519724783672119140625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_178bccb9e577864a
  have hBridge3 : q11EdgeS005G008082F00AtanDown = N3.frac (-11843110125) (549755813888) := by simp only [q11EdgeS005G008082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11843110125 : Int) * (-11843110125 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140259257432877515625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G008082F00AtanDown * q11EdgeS005G008082F00AtanDown) = N3.frac (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F00AtanDown ^ 2) = (q11EdgeS005G008082F00AtanDown * q11EdgeS005G008082F00AtanDown) := pow_two q11EdgeS005G008082F00AtanDown
  have hBridge10 : (q11EdgeS005G008082F00AtanDown ^ 2) = N3.frac (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19672659295622206614519724783672119140625 : Int) * (140259257432877515625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2759272584533965934079025247876077679194268513797760009765625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082F00AtanP2 * (q11EdgeS005G008082F00AtanDown ^ 2)) = N3.frac (2759272584533965934079025247876077679194268513797760009765625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2759272584533965934079025247876077679194268513797760009765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2759272584533965934079025247876077679194268513797760009765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082F00AtanP2 * (q11EdgeS005G008082F00AtanDown ^ 2)) = q11EdgeS005G008082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F00AtanDown ^ 2) 2 q11EdgeS005G008082F00AtanP2 q11EdgeS005G008082F00AtanP3 q11EdgeS005G008082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d65dbacf0ead93eb : q11EdgeS005G008082F00AtanP4 = N3.frac (387013523761630814502471032523850455080318774042898773225974693357944488525390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G008082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F00AtanP4_exact : (q11EdgeS005G008082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G008082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G008082F00AtanP4 = N3.frac (387013523761630814502471032523850455080318774042898773225974693357944488525390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d65dbacf0ead93eb
  have hBridge2 : q11EdgeS005G008082F00AtanP3 = N3.frac (2759272584533965934079025247876077679194268513797760009765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6bc7951f3bf581c1
  have hBridge3 : q11EdgeS005G008082F00AtanDown = N3.frac (-11843110125) (549755813888) := by simp only [q11EdgeS005G008082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11843110125 : Int) * (-11843110125 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140259257432877515625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G008082F00AtanDown * q11EdgeS005G008082F00AtanDown) = N3.frac (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F00AtanDown ^ 2) = (q11EdgeS005G008082F00AtanDown * q11EdgeS005G008082F00AtanDown) := pow_two q11EdgeS005G008082F00AtanDown
  have hBridge10 : (q11EdgeS005G008082F00AtanDown ^ 2) = N3.frac (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2759272584533965934079025247876077679194268513797760009765625 : Int) * (140259257432877515625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (387013523761630814502471032523850455080318774042898773225974693357944488525390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082F00AtanP3 * (q11EdgeS005G008082F00AtanDown ^ 2)) = N3.frac (387013523761630814502471032523850455080318774042898773225974693357944488525390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (387013523761630814502471032523850455080318774042898773225974693357944488525390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (387013523761630814502471032523850455080318774042898773225974693357944488525390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082F00AtanP3 * (q11EdgeS005G008082F00AtanDown ^ 2)) = q11EdgeS005G008082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F00AtanDown ^ 2) 3 q11EdgeS005G008082F00AtanP3 q11EdgeS005G008082F00AtanP4 q11EdgeS005G008082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2da3d44ada9c8cc2 : q11EdgeS005G008082F00AtanP5 = N3.frac (54282229459287635829633063366092980591130345124601918799622461718608320987724513746798038482666015625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G008082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F00AtanP5_exact : (q11EdgeS005G008082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G008082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G008082F00AtanP5 = N3.frac (54282229459287635829633063366092980591130345124601918799622461718608320987724513746798038482666015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2da3d44ada9c8cc2
  have hBridge2 : q11EdgeS005G008082F00AtanP4 = N3.frac (387013523761630814502471032523850455080318774042898773225974693357944488525390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d65dbacf0ead93eb
  have hBridge3 : q11EdgeS005G008082F00AtanDown = N3.frac (-11843110125) (549755813888) := by simp only [q11EdgeS005G008082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11843110125 : Int) * (-11843110125 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140259257432877515625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G008082F00AtanDown * q11EdgeS005G008082F00AtanDown) = N3.frac (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F00AtanDown ^ 2) = (q11EdgeS005G008082F00AtanDown * q11EdgeS005G008082F00AtanDown) := pow_two q11EdgeS005G008082F00AtanDown
  have hBridge10 : (q11EdgeS005G008082F00AtanDown ^ 2) = N3.frac (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (387013523761630814502471032523850455080318774042898773225974693357944488525390625 : Int) * (140259257432877515625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (54282229459287635829633063366092980591130345124601918799622461718608320987724513746798038482666015625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082F00AtanP4 * (q11EdgeS005G008082F00AtanDown ^ 2)) = N3.frac (54282229459287635829633063366092980591130345124601918799622461718608320987724513746798038482666015625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54282229459287635829633063366092980591130345124601918799622461718608320987724513746798038482666015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (54282229459287635829633063366092980591130345124601918799622461718608320987724513746798038482666015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082F00AtanP4 * (q11EdgeS005G008082F00AtanDown ^ 2)) = q11EdgeS005G008082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F00AtanDown ^ 2) 4 q11EdgeS005G008082F00AtanP4 q11EdgeS005G008082F00AtanP5 q11EdgeS005G008082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7ff4896cbda9d70b : q11EdgeS005G008082F00AtanP6 = N3.frac (7613585195760752181673530930573416675899892298370085259695888038251499592453584240430912639261237927712500095367431640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G008082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F00AtanP6_exact : (q11EdgeS005G008082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G008082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G008082F00AtanP6 = N3.frac (7613585195760752181673530930573416675899892298370085259695888038251499592453584240430912639261237927712500095367431640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7ff4896cbda9d70b
  have hBridge2 : q11EdgeS005G008082F00AtanP5 = N3.frac (54282229459287635829633063366092980591130345124601918799622461718608320987724513746798038482666015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2da3d44ada9c8cc2
  have hBridge3 : q11EdgeS005G008082F00AtanDown = N3.frac (-11843110125) (549755813888) := by simp only [q11EdgeS005G008082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11843110125 : Int) * (-11843110125 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140259257432877515625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G008082F00AtanDown * q11EdgeS005G008082F00AtanDown) = N3.frac (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F00AtanDown ^ 2) = (q11EdgeS005G008082F00AtanDown * q11EdgeS005G008082F00AtanDown) := pow_two q11EdgeS005G008082F00AtanDown
  have hBridge10 : (q11EdgeS005G008082F00AtanDown ^ 2) = N3.frac (140259257432877515625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54282229459287635829633063366092980591130345124601918799622461718608320987724513746798038482666015625 : Int) * (140259257432877515625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (7613585195760752181673530930573416675899892298370085259695888038251499592453584240430912639261237927712500095367431640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082F00AtanP5 * (q11EdgeS005G008082F00AtanDown ^ 2)) = N3.frac (7613585195760752181673530930573416675899892298370085259695888038251499592453584240430912639261237927712500095367431640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7613585195760752181673530930573416675899892298370085259695888038251499592453584240430912639261237927712500095367431640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (7613585195760752181673530930573416675899892298370085259695888038251499592453584240430912639261237927712500095367431640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082F00AtanP5 * (q11EdgeS005G008082F00AtanDown ^ 2)) = q11EdgeS005G008082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F00AtanDown ^ 2) 5 q11EdgeS005G008082F00AtanP5 q11EdgeS005G008082F00AtanP6 q11EdgeS005G008082F00AtanP5_exact hBridge19
def q11EdgeS005G008082F00AtanSeries : QI := ⟨((-117322125364867091521354405268412469255481963130987757775024542219595136267912950037180218658578375798620648890331642003920351864499624515708489382924125 : Rat) / (13 * 2 ^ 507)), ((-117322125359913144847088631321953330265331356286777383386587730558209458576316267640963689998815788267643843599260217733014120943909184665349206215323811 : Rat) / (13 * 2 ^ 507))⟩
def q11EdgeS005G008082F00AtanShifted : QI := ⟨((1615418530860470727053245409066854342068351827637505439594895345897010282970237647883582238917537308134363330455249952402379350102852086085744699355905867201458485859839 : Rat) / (6198883056640625 * 2 ^ 507)), ((1615418530862832952909889417664227502936926234499636319654006609184555171228836394771136643794713576707314917524142302021484358401238993571953911030831035855919745067521 : Rat) / (6198883056640625 * 2 ^ 507))⟩
def q11EdgeS005G008082F00AtanPositive : QI := ⟨((2464402590940527262309577966110989520979947725160428079550049564767686475530452513530737769228495521720933249483168017695324708738442576489553985311677289611273976419839 : Rat) / (6198883056640625 * 2 ^ 507)), ((2464402590942889488179208448677677209531069576498498531441074996328717643776625353370333720539162015273585309940804493914454597070294535527008260565428297532609402759681 : Rat) / (6198883056640625 * 2 ^ 507))⟩
def q11EdgeS005G008082F00AtanValue : QI := ⟨((521627215875 : Rat) / 549755813888), ((130406803969 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_f317b808add913a4 : q11EdgeS005G008082F00AtanSeries.lo = N3.frac (-117322125364867091521354405268412469255481963130987757775024542219595136267912950037180218658578375798620648890331642003920351864499624515708489382924125) (((13 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G008082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4f04b13c0a55f004 : q11EdgeS005G008082F00AtanSeries.hi = N3.frac (-117322125359913144847088631321953330265331356286777383386587730558209458576316267640963689998815788267643843599260217733014120943909184665349206215323811) (((13 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G008082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F00AtanSeries_exact : atser q11EdgeS005G008082F00AtanRatio = q11EdgeS005G008082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G008082F00AtanRatio q11EdgeS005G008082F00AtanDown q11EdgeS005G008082F00AtanUp q11EdgeS005G008082F00AtanH0 q11EdgeS005G008082F00AtanP6 q11EdgeS005G008082F00AtanSeries
    q11EdgeS005G008082F00AtanDown_exact q11EdgeS005G008082F00AtanUp_exact q11EdgeS005G008082F00AtanH0_exact q11EdgeS005G008082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082F00AtanDown = N3.frac (-11843110125) (549755813888) := by simp only [q11EdgeS005G008082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G008082F00AtanUp = N3.frac (-23686220249) (1099511627776) := by simp only [q11EdgeS005G008082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G008082F00AtanH0 = N3.frac (2521338411461701856987729943795701984331466329597916604890042358748766985930886854285217251994997480228681256551089349) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_270bac363a7993e5
  have hBridge7 : q11EdgeS005G008082F00AtanP6 = N3.frac (7613585195760752181673530930573416675899892298370085259695888038251499592453584240430912639261237927712500095367431640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7ff4896cbda9d70b
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-11843110125 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G008082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt15 : (-11843110125 : Int) * (2521338411461701856987729943795701984331466329597916604890042358748766985930886854285217251994997480228681256551089349 : Int) * (((1 * 2 ^ 429 : Nat) : Int) : Int) = (-29860488469333497312222686498132559102118580244157673322278885170576404622343818654214656074926631107445782304857928848921558625 : Int) * 549755813888 * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G008082F00AtanDown * q11EdgeS005G008082F00AtanH0) = N3.frac (-29860488469333497312222686498132559102118580244157673322278885170576404622343818654214656074926631107445782304857928848921558625) (((1 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G008082F00AtanDown) = N3.frac (11843110125) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-11843110125) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11843110125 : Int) * (7613585195760752181673530930573416675899892298370085259695888038251499592453584240430912639261237927712500095367431640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (90168527919464271240393633608374703090193857965236277736217626046682722119820417110387775841025239421725927968509495258331298828125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G008082F00AtanDown) * q11EdgeS005G008082F00AtanP6) = N3.frac (90168527919464271240393633608374703090193857965236277736217626046682722119820417110387775841025239421725927968509495258331298828125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (90168527919464271240393633608374703090193857965236277736217626046682722119820417110387775841025239421725927968509495258331298828125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (90168527919464271240393633608374703090193857965236277736217626046682722119820417110387775841025239421725927968509495258331298828125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G008082F00AtanDown) * q11EdgeS005G008082F00AtanP6) / (13 : Rat)) = N3.frac (90168527919464271240393633608374703090193857965236277736217626046682722119820417110387775841025239421725927968509495258331298828125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt33 : ((-29860488469333497312222686498132559102118580244157673322278885170576404622343818654214656074926631107445782304857928848921558625 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (90168527919464271240393633608374703090193857965236277736217626046682722119820417110387775841025239421725927968509495258331298828125 : Int) * ((1 * 2 ^ 429 : Nat) : Int)) * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (-117322125364867091521354405268412469255481963130987757775024542219595136267912950037180218658578375798620648890331642003920351864499624515708489382924125 : Int) * ((1 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G008082F00AtanDown * q11EdgeS005G008082F00AtanH0) - (((-q11EdgeS005G008082F00AtanDown) * q11EdgeS005G008082F00AtanP6) / (13 : Rat))) = N3.frac (-117322125364867091521354405268412469255481963130987757775024542219595136267912950037180218658578375798620648890331642003920351864499624515708489382924125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt38 : ((-29860488469333497312222686498132559102118580244157673322278885170576404622343818654214656074926631107445782304857928848921558625 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (90168527919464271240393633608374703090193857965236277736217626046682722119820417110387775841025239421725927968509495258331298828125 : Int) * ((1 * 2 ^ 429 : Nat) : Int)) * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (-117322125364867091521174068212573540713001175863771008368844154503664663712440514785086853214338734964399873338649591525076900008562605525191826785267875 : Int) * ((1 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G008082F00AtanDown * q11EdgeS005G008082F00AtanH0) + (((-q11EdgeS005G008082F00AtanDown) * q11EdgeS005G008082F00AtanP6) / (13 : Rat))) = N3.frac (-117322125364867091521174068212573540713001175863771008368844154503664663712440514785086853214338734964399873338649591525076900008562605525191826785267875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-23686220249 : Int) * 549755813888 - (-11843110125 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G008082F00AtanUp - q11EdgeS005G008082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt48 : ((-117322125364867091521174068212573540713001175863771008368844154503664663712440514785086853214338734964399873338649591525076900008562605525191826785267875 : Int) * 1099511627776 + (1 : Int) * ((13 * 2 ^ 507 : Nat) : Int)) * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (-117322125359913144847088631321953330265331356286777383386587730558209458576316267640963689998815788267643843599260217733014120943909184665349206215323811 : Int) * ((13 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G008082F00AtanDown * q11EdgeS005G008082F00AtanH0) + (((-q11EdgeS005G008082F00AtanDown) * q11EdgeS005G008082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G008082F00AtanUp - q11EdgeS005G008082F00AtanDown)) = N3.frac (-117322125359913144847088631321953330265331356286777383386587730558209458576316267640963689998815788267643843599260217733014120943909184665349206215323811) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G008082F00AtanSeries.lo = N3.frac (-117322125364867091521354405268412469255481963130987757775024542219595136267912950037180218658578375798620648890331642003920351864499624515708489382924125) (((13 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f317b808add913a4
  have hBridge53 : q11EdgeS005G008082F00AtanSeries.hi = N3.frac (-117322125359913144847088631321953330265331356286777383386587730558209458576316267640963689998815788267643843599260217733014120943909184665349206215323811) (((13 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4f04b13c0a55f004
  have hInt54 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt55 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt56 : (-117322125364867091521354405268412469255481963130987757775024542219595136267912950037180218658578375798620648890331642003920351864499624515708489382924125 : Int) * ((13 * 2 ^ 507 : Nat) : Int) = (-117322125364867091521354405268412469255481963130987757775024542219595136267912950037180218658578375798620648890331642003920351864499624515708489382924125 : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G008082F00AtanDown * q11EdgeS005G008082F00AtanH0) - (((-q11EdgeS005G008082F00AtanDown) * q11EdgeS005G008082F00AtanP6) / (13 : Rat))) = q11EdgeS005G008082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt59 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt60 : (-117322125359913144847088631321953330265331356286777383386587730558209458576316267640963689998815788267643843599260217733014120943909184665349206215323811 : Int) * ((13 * 2 ^ 507 : Nat) : Int) = (-117322125359913144847088631321953330265331356286777383386587730558209458576316267640963689998815788267643843599260217733014120943909184665349206215323811 : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G008082F00AtanDown * q11EdgeS005G008082F00AtanH0) + (((-q11EdgeS005G008082F00AtanDown) * q11EdgeS005G008082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G008082F00AtanUp - q11EdgeS005G008082F00AtanDown)) = q11EdgeS005G008082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_5cd8599eb485a46f : q11EdgeS005G008082F00AtanShifted.lo = N3.frac (1615418530860470727053245409066854342068351827637505439594895345897010282970237647883582238917537308134363330455249952402379350102852086085744699355905867201458485859839) (((6198883056640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G008082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3c7434a7fe440521 : q11EdgeS005G008082F00AtanShifted.hi = N3.frac (1615418530862832952909889417664227502936926234499636319654006609184555171228836394771136643794713576707314917524142302021484358401238993571953911030831035855919745067521) (((6198883056640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G008082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F00AtanShifted_exact : atanS q11EdgeS005G008082F00AtanReduced = q11EdgeS005G008082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G008082F00AtanReduced q11EdgeS005G008082F00AtanRatio q11EdgeS005G008082F00AtanIndex q11EdgeS005G008082F00AtanSeries q11EdgeS005G008082F00AtanShifted
    q11EdgeS005G008082F00AtanIndex_exact q11EdgeS005G008082F00AtanRatio_exact q11EdgeS005G008082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G008082F00AtanSeries.lo = N3.frac (-117322125364867091521354405268412469255481963130987757775024542219595136267912950037180218658578375798620648890331642003920351864499624515708489382924125) (((13 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f317b808add913a4
  have hBridge9 : q11EdgeS005G008082F00AtanSeries.hi = N3.frac (-117322125359913144847088631321953330265331356286777383386587730558209458576316267640963689998815788267643843599260217733014120943909184665349206215323811) (((13 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4f04b13c0a55f004
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt12 : (((6198883056640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt13 : ((643501108793284386802 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (-117322125364867091521354405268412469255481963130987757775024542219595136267912950037180218658578375798620648890331642003920351864499624515708489382924125 : Int) * 1000000000000000000000) * (((6198883056640625 * 2 ^ 507 : Nat) : Int) : Int) = (1615418530860470727053245409066854342068351827637505439594895345897010282970237647883582238917537308134363330455249952402379350102852086085744699355905867201458485859839 : Int) * 1000000000000000000000 * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G008082F00AtanSeries.lo) = N3.frac (1615418530860470727053245409066854342068351827637505439594895345897010282970237647883582238917537308134363330455249952402379350102852086085744699355905867201458485859839) (((6198883056640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt17 : (((6198883056640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt18 : ((643501108793284386803 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (-117322125359913144847088631321953330265331356286777383386587730558209458576316267640963689998815788267643843599260217733014120943909184665349206215323811 : Int) * 1000000000000000000000) * (((6198883056640625 * 2 ^ 507 : Nat) : Int) : Int) = (1615418530862832952909889417664227502936926234499636319654006609184555171228836394771136643794713576707314917524142302021484358401238993571953911030831035855919745067521 : Int) * 1000000000000000000000 * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G008082F00AtanSeries.hi) = N3.frac (1615418530862832952909889417664227502936926234499636319654006609184555171228836394771136643794713576707314917524142302021484358401238993571953911030831035855919745067521) (((6198883056640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G008082F00AtanShifted.lo = N3.frac (1615418530860470727053245409066854342068351827637505439594895345897010282970237647883582238917537308134363330455249952402379350102852086085744699355905867201458485859839) (((6198883056640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5cd8599eb485a46f
  have hBridge21 : q11EdgeS005G008082F00AtanShifted.hi = N3.frac (1615418530862832952909889417664227502936926234499636319654006609184555171228836394771136643794713576707314917524142302021484358401238993571953911030831035855919745067521) (((6198883056640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3c7434a7fe440521
  have hInt22 : (((6198883056640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt23 : (((6198883056640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt24 : (1615418530860470727053245409066854342068351827637505439594895345897010282970237647883582238917537308134363330455249952402379350102852086085744699355905867201458485859839 : Int) * ((6198883056640625 * 2 ^ 507 : Nat) : Int) = (1615418530860470727053245409066854342068351827637505439594895345897010282970237647883582238917537308134363330455249952402379350102852086085744699355905867201458485859839 : Int) * ((6198883056640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G008082F00AtanSeries.lo) = q11EdgeS005G008082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((6198883056640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt27 : (((6198883056640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt28 : (1615418530862832952909889417664227502936926234499636319654006609184555171228836394771136643794713576707314917524142302021484358401238993571953911030831035855919745067521 : Int) * ((6198883056640625 * 2 ^ 507 : Nat) : Int) = (1615418530862832952909889417664227502936926234499636319654006609184555171228836394771136643794713576707314917524142302021484358401238993571953911030831035855919745067521 : Int) * ((6198883056640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G008082F00AtanSeries.hi) = q11EdgeS005G008082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G008082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6167b49b6a0fa758 : q11EdgeS005G008082F00AtanPositive.lo = N3.frac (2464402590940527262309577966110989520979947725160428079550049564767686475530452513530737769228495521720933249483168017695324708738442576489553985311677289611273976419839) (((6198883056640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G008082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f697e7844d22def7 : q11EdgeS005G008082F00AtanPositive.hi = N3.frac (2464402590942889488179208448677677209531069576498498531441074996328717643776625353370333720539162015273585309940804493914454597070294535527008260565428297532609402759681) (((6198883056640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G008082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F00AtanPositive_exact : atanP q11EdgeS005G008082F00AtanMagnitude = q11EdgeS005G008082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G008082F00AtanMagnitude q11EdgeS005G008082F00AtanReduced q11EdgeS005G008082F00AtanShifted q11EdgeS005G008082F00AtanPositive
    q11EdgeS005G008082F00AtanReduced_exact q11EdgeS005G008082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082F00AtanMagnitude = N3.frac (4092251241712609462941) (2933632821575000000000) := by simp only [q11EdgeS005G008082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 2933632821575000000000 < (4092251241712609462941 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G008082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G008082F00AtanShifted.lo = N3.frac (1615418530860470727053245409066854342068351827637505439594895345897010282970237647883582238917537308134363330455249952402379350102852086085744699355905867201458485859839) (((6198883056640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5cd8599eb485a46f
  have hBridge24 : q11EdgeS005G008082F00AtanShifted.hi = N3.frac (1615418530862832952909889417664227502936926234499636319654006609184555171228836394771136643794713576707314917524142302021484358401238993571953911030831035855919745067521) (((6198883056640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3c7434a7fe440521
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((6198883056640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt32 : (((6198883056640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt33 : ((157079632679489661923 : Int) * ((6198883056640625 * 2 ^ 507 : Nat) : Int) - (1615418530862832952909889417664227502936926234499636319654006609184555171228836394771136643794713576707314917524142302021484358401238993571953911030831035855919745067521 : Int) * 100000000000000000000) * (((6198883056640625 * 2 ^ 507 : Nat) : Int) : Int) = (2464402590940527262309577966110989520979947725160428079550049564767686475530452513530737769228495521720933249483168017695324708738442576489553985311677289611273976419839 : Int) * 100000000000000000000 * ((6198883056640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G008082F00AtanShifted.hi) = N3.frac (2464402590940527262309577966110989520979947725160428079550049564767686475530452513530737769228495521720933249483168017695324708738442576489553985311677289611273976419839) (((6198883056640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((6198883056640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt42 : (((6198883056640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt43 : ((314159265358979323847 : Int) * ((6198883056640625 * 2 ^ 507 : Nat) : Int) - (1615418530860470727053245409066854342068351827637505439594895345897010282970237647883582238917537308134363330455249952402379350102852086085744699355905867201458485859839 : Int) * 200000000000000000000) * (((6198883056640625 * 2 ^ 507 : Nat) : Int) : Int) = (2464402590942889488179208448677677209531069576498498531441074996328717643776625353370333720539162015273585309940804493914454597070294535527008260565428297532609402759681 : Int) * 200000000000000000000 * ((6198883056640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G008082F00AtanShifted.lo) = N3.frac (2464402590942889488179208448677677209531069576498498531441074996328717643776625353370333720539162015273585309940804493914454597070294535527008260565428297532609402759681) (((6198883056640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G008082F00AtanPositive.lo = N3.frac (2464402590940527262309577966110989520979947725160428079550049564767686475530452513530737769228495521720933249483168017695324708738442576489553985311677289611273976419839) (((6198883056640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6167b49b6a0fa758
  have hBridge46 : q11EdgeS005G008082F00AtanPositive.hi = N3.frac (2464402590942889488179208448677677209531069576498498531441074996328717643776625353370333720539162015273585309940804493914454597070294535527008260565428297532609402759681) (((6198883056640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f697e7844d22def7
  have hInt47 : (((6198883056640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt48 : (((6198883056640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt49 : (2464402590940527262309577966110989520979947725160428079550049564767686475530452513530737769228495521720933249483168017695324708738442576489553985311677289611273976419839 : Int) * ((6198883056640625 * 2 ^ 507 : Nat) : Int) = (2464402590940527262309577966110989520979947725160428079550049564767686475530452513530737769228495521720933249483168017695324708738442576489553985311677289611273976419839 : Int) * ((6198883056640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G008082F00AtanShifted.hi) = q11EdgeS005G008082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((6198883056640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt52 : (((6198883056640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt53 : (2464402590942889488179208448677677209531069576498498531441074996328717643776625353370333720539162015273585309940804493914454597070294535527008260565428297532609402759681 : Int) * ((6198883056640625 * 2 ^ 507 : Nat) : Int) = (2464402590942889488179208448677677209531069576498498531441074996328717643776625353370333720539162015273585309940804493914454597070294535527008260565428297532609402759681 : Int) * ((6198883056640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G008082F00AtanShifted.lo) = q11EdgeS005G008082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G008082F00AtanValue_exact : atanI q11EdgeS005G008082F00AtanArgument = q11EdgeS005G008082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G008082F00AtanArgument q11EdgeS005G008082F00AtanMagnitude q11EdgeS005G008082F00AtanPositive q11EdgeS005G008082F00AtanValue
    q11EdgeS005G008082F00AtanMagnitude_exact q11EdgeS005G008082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082F00AtanArgument = N3.frac (4092251241712609462941) (2933632821575000000000) := by simp only [q11EdgeS005G008082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 2933632821575000000000 ≤ (4092251241712609462941 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G008082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082F00AtanPositive.lo = N3.frac (2464402590940527262309577966110989520979947725160428079550049564767686475530452513530737769228495521720933249483168017695324708738442576489553985311677289611273976419839) (((6198883056640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6167b49b6a0fa758
  have hBridge10 : q11EdgeS005G008082F00AtanPositive.hi = N3.frac (2464402590942889488179208448677677209531069576498498531441074996328717643776625353370333720539162015273585309940804493914454597070294535527008260565428297532609402759681) (((6198883056640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f697e7844d22def7
  have hInt11 : 0 < ((6198883056640625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 6198883056640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt12 : (1043254431750 : Int) * ((6198883056640625 * 2 ^ 507 : Nat) : Int) ≤ (2464402590940527262309577966110989520979947725160428079550049564767686475530452513530737769228495521720933249483168017695324708738442576489553985311677289611273976419839 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1732098094573286922074540726356398560569024515451133878442590623691470134637619578576026319106530918178509933764680745763633387203724207048701385303624094485419669848064 rfl
  have hInt13 : (2464402590940527262309577966110989520979947725160428079550049564767686475530452513530737769228495521720933249483168017695324708738442576489553985311677289611273976419839 : Int) * 1099511627776 < ((1043254431750 : Int)+1) * ((6198883056640625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 865196699289618614434948168831515805813809139246122119072227966716839152060425417364068358642294401826466072928329564485379328561443646326132041128375905514580330151935 rfl
  have hBridge14 : (rdn q11EdgeS005G008082F00AtanPositive.lo) = N3.frac (1043254431750) 1099511627776 := root129_rdn_cert (1043254431750 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((6198883056640625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 6198883056640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt16 : ((1043254431752 : Int)-1) * ((6198883056640625 * 2 ^ 507 : Nat) : Int) < (2464402590942889488179208448677677209531069576498498531441074996328717643776625353370333720539162015273585309940804493914454597070294535527008260565428297532609402759681 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1732098111802370436092222742631389949830717098423147502410036520703583062214261746366088638896381753709779384439888025642277421364380689095994128259808869100042852499455 rfl
  have hInt17 : (2464402590942889488179208448677677209531069576498498531441074996328717643776625353370333720539162015273585309940804493914454597070294535527008260565428297532609402759681 : Int) * 1099511627776 ≤ (1043254431752 : Int) * ((6198883056640625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 865196682060535100417266152556524416552116556274108495104782069704726224483783249574006038852443566295196622253122284606735294400787164278839298172191130899957147500544 rfl
  have hBridge18 : (rup q11EdgeS005G008082F00AtanPositive.hi) = N3.frac (1043254431752) 1099511627776 := root129_rup_cert (1043254431752 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G008082F00AtanValue.lo = N3.frac (521627215875) (549755813888) := by simp only [q11EdgeS005G008082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G008082F00AtanValue.hi = N3.frac (130406803969) (137438953472) := by simp only [q11EdgeS005G008082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1043254431750 : Int) * 549755813888 = (521627215875 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G008082F00AtanPositive.lo) = q11EdgeS005G008082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1043254431752 : Int) * 137438953472 = (130406803969 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G008082F00AtanPositive.hi) = q11EdgeS005G008082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G008082F00 : EV := ⟨⟨((624124733057 : Rat) / 1099511627776), ((312062366531 : Rat) / 549755813888)⟩, ⟨((371252811515 : Rat) / 549755813888), ((742505623031 : Rat) / 1099511627776)⟩, ⟨((521627215875 : Rat) / 549755813888), ((130406803969 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G008082F00AtU_exact : edge q11EdgeS005G008082F00U q11EdgeS005G008082Y = q11EdgeS005G008082F00 := by
  refine q11Edge082_exact q11EdgeS005G008082F00U q11EdgeS005G008082Y q11EdgeS005G008082F00LogArgument q11EdgeS005G008082F00AtanArgument q11EdgeS005G008082F00LogValue q11EdgeS005G008082F00AtanValue q11EdgeS005G008082F00
    q11EdgeS005G008082F00LogArgument_exact q11EdgeS005G008082F00AtanArgument_exact q11EdgeS005G008082F00LogValue_exact q11EdgeS005G008082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082F00U = N3.frac (4092251241712609462941) (2562896631539764045000) := by simp only [q11EdgeS005G008082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 2562896631539764045000 ≤ (4092251241712609462941 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G008082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (512579326307952809 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 512579326307952809 ≤ (586726564315000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G008082F00LogValue.lo = N3.frac (371252811515) (274877906944) := by simp only [q11EdgeS005G008082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G008082F00LogValue.hi = N3.frac (742505623031) (549755813888) := by simp only [q11EdgeS005G008082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (371252811515 : Int) * (549755813888 : Int) = (371252811515 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F00LogValue.lo) = N3.frac (371252811515) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (742505623031 : Int) * (1099511627776 : Int) = (742505623031 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F00LogValue.hi) = N3.frac (742505623031) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G008082F00AtanValue.lo = N3.frac (521627215875) (549755813888) := by simp only [q11EdgeS005G008082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G008082F00AtanValue.hi = N3.frac (130406803969) (137438953472) := by simp only [q11EdgeS005G008082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((371252811515 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-178503002373 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F00LogValue.lo) - (1 : Rat)) = N3.frac (-178503002373) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1408967323582956633194454056960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4092251241712609462941 : Int) * (-178503002373 : Int) * (1408967323582956633194454056960000 : Int) = (-730479133110338123547379578558993 : Int) * 2562896631539764045000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F00LogValue.lo) - (1 : Rat))) = N3.frac (-730479133110338123547379578558993) (1408967323582956633194454056960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (4403022886196739478732668928 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (586726564315000000 : Int) * (521627215875 : Int) * (4403022886196739478732668928 : Int) = (4782071003492774632822265625 : Int) * 512579326307952809 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G008082Y * q11EdgeS005G008082F00AtanValue.lo) = N3.frac (4782071003492774632822265625) (4403022886196739478732668928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1408967323582956633194454056960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (4403022886196739478732668928 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1408967323582956633194454056960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-730479133110338123547379578558993 : Int) * 4403022886196739478732668928 + (4782071003492774632822265625 : Int) * 1408967323582956633194454056960000) * (1408967323582956633194454056960000 : Int) = (799783588007349758955745421441007 : Int) * 1408967323582956633194454056960000 * 4403022886196739478732668928 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082F00AtanValue.lo)) = N3.frac (799783588007349758955745421441007) (1408967323582956633194454056960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((742505623031 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-357006004745 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F00LogValue.hi) - (1 : Rat)) = N3.frac (-357006004745) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (563586929433182653277781622784000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (4092251241712609462941 : Int) * (-357006004745 : Int) * (563586929433182653277781622784000 : Int) = (-292191653243316799170609309531009 : Int) * 2562896631539764045000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F00LogValue.hi) - (1 : Rat))) = N3.frac (-292191653243316799170609309531009) (563586929433182653277781622784000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1100755721549184869683167232 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (586726564315000000 : Int) * (130406803969 : Int) * (1100755721549184869683167232 : Int) = (1195517750875485558847421875 : Int) * 512579326307952809 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G008082Y * q11EdgeS005G008082F00AtanValue.hi) = N3.frac (1195517750875485558847421875) (1100755721549184869683167232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (563586929433182653277781622784000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1100755721549184869683167232 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (563586929433182653277781622784000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-292191653243316799170609309531009 : Int) * 1100755721549184869683167232 + (1195517750875485558847421875 : Int) * 563586929433182653277781622784000) * (563586929433182653277781622784000 : Int) = (319913435204931806959270690468991 : Int) * 563586929433182653277781622784000 * 1100755721549184869683167232 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082F00AtanValue.hi)) = N3.frac (319913435204931806959270690468991) (563586929433182653277781622784000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1408967323582956633194454056960000 : Nat) := by decide +kernel
  have hInt79 : (624124733057 : Int) * 1408967323582956633194454056960000 ≤ (799783588007349758955745421441007 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (799783588007349758955745421441007 : Int) * 1099511627776 < ((624124733057 : Int)+1) * 1408967323582956633194454056960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082F00AtanValue.lo))) = N3.frac (624124733057) 1099511627776 := root129_rdn_cert (624124733057 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (563586929433182653277781622784000 : Nat) := by decide +kernel
  have hInt83 : ((624124733062 : Int)-1) * 563586929433182653277781622784000 < (319913435204931806959270690468991 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (319913435204931806959270690468991 : Int) * 1099511627776 ≤ (624124733062 : Int) * 563586929433182653277781622784000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082F00AtanValue.hi))) = N3.frac (624124733062) 1099511627776 := root129_rup_cert (624124733062 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G008082F00.g.lo = N3.frac (624124733057) (1099511627776) := by simp only [q11EdgeS005G008082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (624124733057 : Int) * 1099511627776 = (624124733057 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082F00AtanValue.lo))) = q11EdgeS005G008082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G008082F00.g.hi = N3.frac (312062366531) (549755813888) := by simp only [q11EdgeS005G008082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (624124733062 : Int) * 549755813888 = (312062366531 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G008082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082F00AtanValue.hi))) = q11EdgeS005G008082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G008082F00.l.lo = N3.frac (371252811515) (549755813888) := by simp only [q11EdgeS005G008082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (371252811515 : Int) * 549755813888 = (371252811515 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F00LogValue.lo) = q11EdgeS005G008082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G008082F00.l.hi = N3.frac (742505623031) (1099511627776) := by simp only [q11EdgeS005G008082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (742505623031 : Int) * 1099511627776 = (742505623031 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F00LogValue.hi) = q11EdgeS005G008082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G008082F00.a.lo = N3.frac (521627215875) (549755813888) := by simp only [q11EdgeS005G008082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (521627215875 : Int) * 549755813888 = (521627215875 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G008082F00AtanValue.lo = q11EdgeS005G008082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G008082F00.a.hi = N3.frac (130406803969) (137438953472) := by simp only [q11EdgeS005G008082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (130406803969 : Int) * 137438953472 = (130406803969 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G008082F00AtanValue.hi = q11EdgeS005G008082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G008082F00_exact : edge (q11EdgeS005G008082X + frequencyEdge 0) q11EdgeS005G008082Y = q11EdgeS005G008082F00 := by
  rw [q11EdgeS005G008082F00U_exact]
  exact q11EdgeS005G008082F00AtU_exact

end Li2Lean.P0.Q11Data
end
