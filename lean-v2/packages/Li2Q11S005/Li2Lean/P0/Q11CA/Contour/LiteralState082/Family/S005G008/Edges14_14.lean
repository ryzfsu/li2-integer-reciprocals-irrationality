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

def q11EdgeS005G008082E0U : Rat := ((2810802925942727440441 : Rat) / 2562896631539764045000)
def q11EdgeS005G008082E0LogArgument : Rat := ((16506814620310293505508012206810439202274481 : Rat) / 6568439143957869066222210014274762025000000)
def q11EdgeS005G008082E0AtanArgument : Rat := ((2810802925942727440441 : Rat) / 2933632821575000000000)
theorem q11EdgeS005G008082E0U_exact : q11EdgeS005G008082X = q11EdgeS005G008082E0U := by
  have hBridge1 : q11EdgeS005G008082X = N3.frac (2810802925942727440441) (2562896631539764045000) := by simp only [q11EdgeS005G008082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082E0U = N3.frac (2810802925942727440441) (2562896631539764045000) := by simp only [q11EdgeS005G008082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2810802925942727440441 : Int) * 2562896631539764045000 = (2810802925942727440441 : Int) * 2562896631539764045000 := by decide +kernel
  have hBridge6 : q11EdgeS005G008082X = q11EdgeS005G008082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G008082E0LogArgument_exact : q11EdgeS005G008082E0U ^ 2 + q11EdgeS005G008082Y ^ 2 = q11EdgeS005G008082E0LogArgument := by
  have hBridge1 : q11EdgeS005G008082E0U = N3.frac (2810802925942727440441) (2562896631539764045000) := by simp only [q11EdgeS005G008082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2810802925942727440441 : Int) * (2810802925942727440441 : Int) * (6568439143957869066222210014274762025000000 : Int) = (7900613088488197720027387206810439202274481 : Int) * 2562896631539764045000 * 2562896631539764045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082E0U * q11EdgeS005G008082E0U) = N3.frac (7900613088488197720027387206810439202274481) (6568439143957869066222210014274762025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082E0U ^ 2) = (q11EdgeS005G008082E0U * q11EdgeS005G008082E0U) := pow_two q11EdgeS005G008082E0U
  have hBridge8 : (q11EdgeS005G008082E0U ^ 2) = N3.frac (7900613088488197720027387206810439202274481) (6568439143957869066222210014274762025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((7900613088488197720027387206810439202274481 : Int) * 262737565758314762648888400570990481 + (344248061272883831419225000000000000 : Int) * 6568439143957869066222210014274762025000000) * (6568439143957869066222210014274762025000000 : Int) = (16506814620310293505508012206810439202274481 : Int) * 6568439143957869066222210014274762025000000 * 262737565758314762648888400570990481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G008082E0U ^ 2) + (q11EdgeS005G008082Y ^ 2)) = N3.frac (16506814620310293505508012206810439202274481) (6568439143957869066222210014274762025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G008082E0LogArgument = N3.frac (16506814620310293505508012206810439202274481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16506814620310293505508012206810439202274481 : Int) * 6568439143957869066222210014274762025000000 = (16506814620310293505508012206810439202274481 : Int) * 6568439143957869066222210014274762025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G008082E0U ^ 2) + (q11EdgeS005G008082Y ^ 2)) = q11EdgeS005G008082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G008082E0AtanArgument_exact : q11EdgeS005G008082E0U / q11EdgeS005G008082Y = q11EdgeS005G008082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G008082E0U = N3.frac (2810802925942727440441) (2562896631539764045000) := by simp only [q11EdgeS005G008082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082Y = N3.frac (586726564315000000) (512579326307952809) := by simp only [q11EdgeS005G008082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (586726564315000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2810802925942727440441 : Int) * 512579326307952809 * (2933632821575000000000 : Int) = (2810802925942727440441 : Int) * 2562896631539764045000 * (586726564315000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082E0U / q11EdgeS005G008082Y) = N3.frac (2810802925942727440441) (2933632821575000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G008082E0AtanArgument = N3.frac (2810802925942727440441) (2933632821575000000000) := by simp only [q11EdgeS005G008082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2810802925942727440441 : Int) * 2933632821575000000000 = (2810802925942727440441 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G008082E0U / q11EdgeS005G008082Y) = q11EdgeS005G008082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G008082E0LogK : Int := 1
def q11EdgeS005G008082E0LogDown : Rat := ((86347733337 : Rat) / 68719476736)
def q11EdgeS005G008082E0LogUp : Rat := ((1381563733393 : Rat) / 1099511627776)
def q11EdgeS005G008082E0LogY : Rat := ((17628256601 : Rat) / 155067210073)
theorem q11EdgeS005G008082E0LogK_exact : logRed q11EdgeS005G008082E0LogArgument = q11EdgeS005G008082E0LogK := by
  have hBridge1 : q11EdgeS005G008082E0LogArgument = N3.frac (16506814620310293505508012206810439202274481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (6568439143957869066222210014274762025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-1633440201076001606975471498528699269036079 : Int) * 16506814620310293505508012206810439202274481 + (4104916556519576229905293274007622736054930 : Int) * 6568439143957869066222210014274762025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G008082E0LogArgument.num = (16506814620310293505508012206810439202274481 : Int) ∧ q11EdgeS005G008082E0LogArgument.den = (6568439143957869066222210014274762025000000 : Nat) := N3.canonical hInt2 (-1633440201076001606975471498528699269036079) (4104916556519576229905293274007622736054930) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 16506814620310293505508012206810439202274481 := by decide +kernel
  have hInt6 : (16506814620310293505508012206810439202274481 : Nat) < 2 ^ (143 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 16506814620310293505508012206810439202274481 = 143 := N3.log2 hInt5 hInt6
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
  have hInt21 : (16506814620310293505508012206810439202274481 : Int) * 1 * (13136878287915738132444420028549524050000000 : Int) = (16506814620310293505508012206810439202274481 : Int) * 6568439143957869066222210014274762025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082E0LogArgument / pow2z (1 : Int)) = N3.frac (16506814620310293505508012206810439202274481) (13136878287915738132444420028549524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (16506814620310293505508012206810439202274481 : Int) * 3 ≤ (4 : Int) * 13136878287915738132444420028549524050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G008082E0LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (13136878287915738132444420028549524050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 13136878287915738132444420028549524050000000 ≤ (16506814620310293505508012206810439202274481 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G008082E0LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G008082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G008082E0LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16506814620310293505508012206810439202274481 : Int) - (Nat.log2 6568439143957869066222210014274762025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G008082E0LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G008082E0LogDown_exact : rdn (q11EdgeS005G008082E0LogArgument / pow2z q11EdgeS005G008082E0LogK) = q11EdgeS005G008082E0LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G008082E0LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G008082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G008082E0LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082E0LogArgument = N3.frac (16506814620310293505508012206810439202274481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (13136878287915738132444420028549524050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16506814620310293505508012206810439202274481 : Int) * 1 * (13136878287915738132444420028549524050000000 : Int) = (16506814620310293505508012206810439202274481 : Int) * 6568439143957869066222210014274762025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082E0LogArgument / pow2z q11EdgeS005G008082E0LogK) = N3.frac (16506814620310293505508012206810439202274481) (13136878287915738132444420028549524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13136878287915738132444420028549524050000000 : Nat) := by decide +kernel
  have hInt17 : (1381563733392 : Int) * 13136878287915738132444420028549524050000000 ≤ (16506814620310293505508012206810439202274481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (16506814620310293505508012206810439202274481 : Int) * 1099511627776 < ((1381563733392 : Int)+1) * 13136878287915738132444420028549524050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G008082E0LogArgument / pow2z q11EdgeS005G008082E0LogK)) = N3.frac (1381563733392) 1099511627776 := root129_rdn_cert (1381563733392 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G008082E0LogDown = N3.frac (86347733337) (68719476736) := by simp only [q11EdgeS005G008082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1381563733392 : Int) * 68719476736 = (86347733337 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G008082E0LogArgument / pow2z q11EdgeS005G008082E0LogK)) = q11EdgeS005G008082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G008082E0LogUp_exact : rup (q11EdgeS005G008082E0LogArgument / pow2z q11EdgeS005G008082E0LogK) = q11EdgeS005G008082E0LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G008082E0LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G008082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G008082E0LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082E0LogArgument = N3.frac (16506814620310293505508012206810439202274481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (13136878287915738132444420028549524050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16506814620310293505508012206810439202274481 : Int) * 1 * (13136878287915738132444420028549524050000000 : Int) = (16506814620310293505508012206810439202274481 : Int) * 6568439143957869066222210014274762025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082E0LogArgument / pow2z q11EdgeS005G008082E0LogK) = N3.frac (16506814620310293505508012206810439202274481) (13136878287915738132444420028549524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13136878287915738132444420028549524050000000 : Nat) := by decide +kernel
  have hInt17 : ((1381563733393 : Int)-1) * 13136878287915738132444420028549524050000000 < (16506814620310293505508012206810439202274481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (16506814620310293505508012206810439202274481 : Int) * 1099511627776 ≤ (1381563733393 : Int) * 13136878287915738132444420028549524050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G008082E0LogArgument / pow2z q11EdgeS005G008082E0LogK)) = N3.frac (1381563733393) 1099511627776 := root129_rup_cert (1381563733393 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G008082E0LogUp = N3.frac (1381563733393) (1099511627776) := by simp only [q11EdgeS005G008082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1381563733393 : Int) * 1099511627776 = (1381563733393 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G008082E0LogArgument / pow2z q11EdgeS005G008082E0LogK)) = q11EdgeS005G008082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G008082E0LogY_exact : logCoordinate q11EdgeS005G008082E0LogDown = q11EdgeS005G008082E0LogY := by
  have hBridge1 : q11EdgeS005G008082E0LogDown = N3.frac (86347733337) (68719476736) := by simp only [q11EdgeS005G008082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((86347733337 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (17628256601 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G008082E0LogDown - (1 : Rat)) = N3.frac (17628256601) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((86347733337 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (155067210073 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G008082E0LogDown + (1 : Rat)) = N3.frac (155067210073) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (155067210073 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (155067210073 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17628256601 : Int) * 68719476736 * (155067210073 : Int) = (17628256601 : Int) * 68719476736 * (155067210073 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G008082E0LogDown - (1 : Rat)) / (q11EdgeS005G008082E0LogDown + (1 : Rat))) = N3.frac (17628256601) (155067210073) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G008082E0LogDown = ((q11EdgeS005G008082E0LogDown - (1 : Rat)) / (q11EdgeS005G008082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G008082E0LogDown = N3.frac (17628256601) (155067210073) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G008082E0LogY = N3.frac (17628256601) (155067210073) := by simp only [q11EdgeS005G008082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (155067210073 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (155067210073 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17628256601 : Int) * 155067210073 = (17628256601 : Int) * 155067210073 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G008082E0LogDown = q11EdgeS005G008082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G008082E0LogH0 : Rat := ((27975921114922595516864016253815723537126526080943357811364286805919735523809327872059560122642192167911257681099692 : Rat) / 27854987727017589604577221254015363131666364883863106946332664476098518007889820825755681443292017307818759421753785)
def q11EdgeS005G008082E0LogH1 : Rat := ((389159370754350356305841782008864258564453541495525463849647468883622670777409201731786633507 : Rat) / 1158411939206526758464366230694891000701967874738500105019415880571831033761522872896149390665)
def q11EdgeS005G008082E0LogH2 : Rat := ((9724874888971832922777171544731732206577377203171748605080481098163552 : Rat) / 48175150319475797364233669903765996944815309356599858033336525962791385)
def q11EdgeS005G008082E0LogH3 : Rat := ((57823494732219638023972122118484248436123095055 : Rat) / 400694265961000006825203932549758214973764021013)
def q11EdgeS005G008082E0LogH4 : Rat := ((267301034915179339977428 : Rat) / 2380538124342567353867571)
def q11EdgeS005G008082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G008082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G008082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G008082E0LogP1 : Rat := ((310755430790700073201 : Rat) / 24045839639823912665329)
def q11EdgeS005G008082E0LogP2 : Rat := ((96568937765913583122423068620066758386401 : Rat) / 578202403984126993975763250432551536758678241)
def q11EdgeS005G008082E0LogP3 : Rat := ((30009321856446781026500006908488470633449980821064051342939601 : Rat) / 13903362285563000682318519452746319464593162873477592506013427406289)
def q11EdgeS005G008082E0LogP4 : Rat := ((9325559741236890698610690013264678725108960611674951007004664652355394865221732801 : Rat) / 334318019973023595516411610590156132958720887370418500727104150237180673524249025366854081)
def q11EdgeS005G008082E0LogP5 : Rat := ((2897968334752479470946073471341879563522587980665514932763077072505178248527639558917943084846762766001 : Rat) / 8038957496974773334654320708229542029340942246425139089850696818498850795927798218111307775841852036888530857649)
def q11EdgeS005G008082E0LogP6 : Rat := ((900559398283814475982985158291748507284222489218780024831396533821611478267702723578913307755243196997317208374871934039201 : Rat) / 193303482843615626131270109200995153895526291032830638820336661219619287773064638887050817519793516773774828709831467635707649876751521)
theorem q11EdgeS005G008082E0LogH6_exact : hsum (q11EdgeS005G008082E0LogY ^ 2) 6 0 = q11EdgeS005G008082E0LogH6 := by
  have hBridge1 : q11EdgeS005G008082E0LogY = N3.frac (17628256601) (155067210073) := by simp only [q11EdgeS005G008082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (155067210073 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (155067210073 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (24045839639823912665329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17628256601 : Int) * (17628256601 : Int) * (24045839639823912665329 : Int) = (310755430790700073201 : Int) * 155067210073 * 155067210073 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogY) = N3.frac (310755430790700073201) (24045839639823912665329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082E0LogY ^ 2) = (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogY) := pow_two q11EdgeS005G008082E0LogY
  have hBridge8 : (q11EdgeS005G008082E0LogY ^ 2) = N3.frac (310755430790700073201) (24045839639823912665329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G008082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G008082E0LogH5_exact : hsum (q11EdgeS005G008082E0LogY ^ 2) 5 1 = q11EdgeS005G008082E0LogH5 := by
  have hBridge1 : q11EdgeS005G008082E0LogY = N3.frac (17628256601) (155067210073) := by simp only [q11EdgeS005G008082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (155067210073 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (155067210073 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (24045839639823912665329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17628256601 : Int) * (17628256601 : Int) * (24045839639823912665329 : Int) = (310755430790700073201 : Int) * 155067210073 * 155067210073 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogY) = N3.frac (310755430790700073201) (24045839639823912665329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082E0LogY ^ 2) = (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogY) := pow_two q11EdgeS005G008082E0LogY
  have hBridge8 : (q11EdgeS005G008082E0LogY ^ 2) = N3.frac (310755430790700073201) (24045839639823912665329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (24045839639823912665329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (310755430790700073201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24045839639823912665329 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082E0LogY ^ 2) * q11EdgeS005G008082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G008082E0LogY ^ 2) * q11EdgeS005G008082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G008082E0LogY ^ 2) * q11EdgeS005G008082E0LogH6)) = q11EdgeS005G008082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082E0LogY ^ 2) 5 0 q11EdgeS005G008082E0LogH6 q11EdgeS005G008082E0LogH5 q11EdgeS005G008082E0LogH6_exact hBridge32
theorem q11EdgeS005G008082E0LogH4_exact : hsum (q11EdgeS005G008082E0LogY ^ 2) 4 2 = q11EdgeS005G008082E0LogH4 := by
  have hBridge1 : q11EdgeS005G008082E0LogY = N3.frac (17628256601) (155067210073) := by simp only [q11EdgeS005G008082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (155067210073 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (155067210073 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (24045839639823912665329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17628256601 : Int) * (17628256601 : Int) * (24045839639823912665329 : Int) = (310755430790700073201 : Int) * 155067210073 * 155067210073 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogY) = N3.frac (310755430790700073201) (24045839639823912665329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082E0LogY ^ 2) = (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogY) := pow_two q11EdgeS005G008082E0LogY
  have hBridge8 : (q11EdgeS005G008082E0LogY ^ 2) = N3.frac (310755430790700073201) (24045839639823912665329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082E0LogH4 = N3.frac (267301034915179339977428) (2380538124342567353867571) := by simp only [q11EdgeS005G008082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (24045839639823912665329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (264504236038063039318619 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (310755430790700073201 : Int) * (1 : Int) * (264504236038063039318619 : Int) = (310755430790700073201 : Int) * 24045839639823912665329 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082E0LogY ^ 2) * q11EdgeS005G008082E0LogH5) = N3.frac (310755430790700073201) (264504236038063039318619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (264504236038063039318619 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2380538124342567353867571 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 264504236038063039318619 + (310755430790700073201 : Int) * 9) * (2380538124342567353867571 : Int) = (267301034915179339977428 : Int) * 9 * 264504236038063039318619 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G008082E0LogY ^ 2) * q11EdgeS005G008082E0LogH5)) = N3.frac (267301034915179339977428) (2380538124342567353867571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2380538124342567353867571 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2380538124342567353867571 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (267301034915179339977428 : Int) * 2380538124342567353867571 = (267301034915179339977428 : Int) * 2380538124342567353867571 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G008082E0LogY ^ 2) * q11EdgeS005G008082E0LogH5)) = q11EdgeS005G008082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082E0LogY ^ 2) 4 1 q11EdgeS005G008082E0LogH5 q11EdgeS005G008082E0LogH4 q11EdgeS005G008082E0LogH5_exact hBridge32
theorem q11EdgeS005G008082E0LogH3_exact : hsum (q11EdgeS005G008082E0LogY ^ 2) 3 3 = q11EdgeS005G008082E0LogH3 := by
  have hBridge1 : q11EdgeS005G008082E0LogY = N3.frac (17628256601) (155067210073) := by simp only [q11EdgeS005G008082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (155067210073 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (155067210073 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (24045839639823912665329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17628256601 : Int) * (17628256601 : Int) * (24045839639823912665329 : Int) = (310755430790700073201 : Int) * 155067210073 * 155067210073 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogY) = N3.frac (310755430790700073201) (24045839639823912665329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082E0LogY ^ 2) = (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogY) := pow_two q11EdgeS005G008082E0LogY
  have hBridge8 : (q11EdgeS005G008082E0LogY ^ 2) = N3.frac (310755430790700073201) (24045839639823912665329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082E0LogH3 = N3.frac (57823494732219638023972122118484248436123095055) (400694265961000006825203932549758214973764021013) := by simp only [q11EdgeS005G008082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082E0LogH4 = N3.frac (267301034915179339977428) (2380538124342567353867571) := by simp only [q11EdgeS005G008082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (24045839639823912665329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2380538124342567353867571 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (57242037994428572403600561792822602139109145859 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (310755430790700073201 : Int) * (267301034915179339977428 : Int) * (57242037994428572403600561792822602139109145859 : Int) = (83065248255866517195937189380235185287707028 : Int) * 24045839639823912665329 * 2380538124342567353867571 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082E0LogY ^ 2) * q11EdgeS005G008082E0LogH4) = N3.frac (83065248255866517195937189380235185287707028) (57242037994428572403600561792822602139109145859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (57242037994428572403600561792822602139109145859 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (400694265961000006825203932549758214973764021013 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 57242037994428572403600561792822602139109145859 + (83065248255866517195937189380235185287707028 : Int) * 7) * (400694265961000006825203932549758214973764021013 : Int) = (57823494732219638023972122118484248436123095055 : Int) * 7 * 57242037994428572403600561792822602139109145859 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G008082E0LogY ^ 2) * q11EdgeS005G008082E0LogH4)) = N3.frac (57823494732219638023972122118484248436123095055) (400694265961000006825203932549758214973764021013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (400694265961000006825203932549758214973764021013 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (400694265961000006825203932549758214973764021013 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (57823494732219638023972122118484248436123095055 : Int) * 400694265961000006825203932549758214973764021013 = (57823494732219638023972122118484248436123095055 : Int) * 400694265961000006825203932549758214973764021013 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G008082E0LogY ^ 2) * q11EdgeS005G008082E0LogH4)) = q11EdgeS005G008082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082E0LogY ^ 2) 3 2 q11EdgeS005G008082E0LogH4 q11EdgeS005G008082E0LogH3 q11EdgeS005G008082E0LogH4_exact hBridge32
theorem q11EdgeS005G008082E0LogH2_exact : hsum (q11EdgeS005G008082E0LogY ^ 2) 2 4 = q11EdgeS005G008082E0LogH2 := by
  have hBridge1 : q11EdgeS005G008082E0LogY = N3.frac (17628256601) (155067210073) := by simp only [q11EdgeS005G008082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (155067210073 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (155067210073 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (24045839639823912665329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17628256601 : Int) * (17628256601 : Int) * (24045839639823912665329 : Int) = (310755430790700073201 : Int) * 155067210073 * 155067210073 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogY) = N3.frac (310755430790700073201) (24045839639823912665329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082E0LogY ^ 2) = (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogY) := pow_two q11EdgeS005G008082E0LogY
  have hBridge8 : (q11EdgeS005G008082E0LogY ^ 2) = N3.frac (310755430790700073201) (24045839639823912665329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082E0LogH2 = N3.frac (9724874888971832922777171544731732206577377203171748605080481098163552) (48175150319475797364233669903765996944815309356599858033336525962791385) := by simp only [q11EdgeS005G008082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082E0LogH3 = N3.frac (57823494732219638023972122118484248436123095055) (400694265961000006825203932549758214973764021013) := by simp only [q11EdgeS005G008082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (24045839639823912665329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (400694265961000006825203932549758214973764021013 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9635030063895159472846733980753199388963061871319971606667305192558277 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (310755430790700073201 : Int) * (57823494732219638023972122118484248436123095055 : Int) * (9635030063895159472846733980753199388963061871319971606667305192558277 : Int) = (17968965015334689986087512795706563522863066370355399682635181121055 : Int) * 24045839639823912665329 * 400694265961000006825203932549758214973764021013 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082E0LogY ^ 2) * q11EdgeS005G008082E0LogH3) = N3.frac (17968965015334689986087512795706563522863066370355399682635181121055) (9635030063895159472846733980753199388963061871319971606667305192558277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9635030063895159472846733980753199388963061871319971606667305192558277 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (48175150319475797364233669903765996944815309356599858033336525962791385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9635030063895159472846733980753199388963061871319971606667305192558277 + (17968965015334689986087512795706563522863066370355399682635181121055 : Int) * 5) * (48175150319475797364233669903765996944815309356599858033336525962791385 : Int) = (9724874888971832922777171544731732206577377203171748605080481098163552 : Int) * 5 * 9635030063895159472846733980753199388963061871319971606667305192558277 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G008082E0LogY ^ 2) * q11EdgeS005G008082E0LogH3)) = N3.frac (9724874888971832922777171544731732206577377203171748605080481098163552) (48175150319475797364233669903765996944815309356599858033336525962791385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48175150319475797364233669903765996944815309356599858033336525962791385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (48175150319475797364233669903765996944815309356599858033336525962791385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9724874888971832922777171544731732206577377203171748605080481098163552 : Int) * 48175150319475797364233669903765996944815309356599858033336525962791385 = (9724874888971832922777171544731732206577377203171748605080481098163552 : Int) * 48175150319475797364233669903765996944815309356599858033336525962791385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G008082E0LogY ^ 2) * q11EdgeS005G008082E0LogH3)) = q11EdgeS005G008082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082E0LogY ^ 2) 2 3 q11EdgeS005G008082E0LogH3 q11EdgeS005G008082E0LogH2 q11EdgeS005G008082E0LogH3_exact hBridge32
theorem q11EdgeS005G008082E0LogH1_exact : hsum (q11EdgeS005G008082E0LogY ^ 2) 1 5 = q11EdgeS005G008082E0LogH1 := by
  have hBridge1 : q11EdgeS005G008082E0LogY = N3.frac (17628256601) (155067210073) := by simp only [q11EdgeS005G008082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (155067210073 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (155067210073 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (24045839639823912665329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17628256601 : Int) * (17628256601 : Int) * (24045839639823912665329 : Int) = (310755430790700073201 : Int) * 155067210073 * 155067210073 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogY) = N3.frac (310755430790700073201) (24045839639823912665329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082E0LogY ^ 2) = (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogY) := pow_two q11EdgeS005G008082E0LogY
  have hBridge8 : (q11EdgeS005G008082E0LogY ^ 2) = N3.frac (310755430790700073201) (24045839639823912665329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082E0LogH1 = N3.frac (389159370754350356305841782008864258564453541495525463849647468883622670777409201731786633507) (1158411939206526758464366230694891000701967874738500105019415880571831033761522872896149390665) := by simp only [q11EdgeS005G008082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082E0LogH2 = N3.frac (9724874888971832922777171544731732206577377203171748605080481098163552) (48175150319475797364233669903765996944815309356599858033336525962791385) := by simp only [q11EdgeS005G008082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (24045839639823912665329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (48175150319475797364233669903765996944815309356599858033336525962791385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1158411939206526758464366230694891000701967874738500105019415880571831033761522872896149390665 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (310755430790700073201 : Int) * (9724874888971832922777171544731732206577377203171748605080481098163552 : Int) * (1158411939206526758464366230694891000701967874738500105019415880571831033761522872896149390665 : Int) = (3022057685508103484386371777233924997130916582692095509842175359678992856901577433070169952 : Int) * 24045839639823912665329 * 48175150319475797364233669903765996944815309356599858033336525962791385 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082E0LogY ^ 2) * q11EdgeS005G008082E0LogH2) = N3.frac (3022057685508103484386371777233924997130916582692095509842175359678992856901577433070169952) (1158411939206526758464366230694891000701967874738500105019415880571831033761522872896149390665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1158411939206526758464366230694891000701967874738500105019415880571831033761522872896149390665 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1158411939206526758464366230694891000701967874738500105019415880571831033761522872896149390665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1158411939206526758464366230694891000701967874738500105019415880571831033761522872896149390665 + (3022057685508103484386371777233924997130916582692095509842175359678992856901577433070169952 : Int) * 3) * (1158411939206526758464366230694891000701967874738500105019415880571831033761522872896149390665 : Int) = (389159370754350356305841782008864258564453541495525463849647468883622670777409201731786633507 : Int) * 3 * 1158411939206526758464366230694891000701967874738500105019415880571831033761522872896149390665 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G008082E0LogY ^ 2) * q11EdgeS005G008082E0LogH2)) = N3.frac (389159370754350356305841782008864258564453541495525463849647468883622670777409201731786633507) (1158411939206526758464366230694891000701967874738500105019415880571831033761522872896149390665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1158411939206526758464366230694891000701967874738500105019415880571831033761522872896149390665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1158411939206526758464366230694891000701967874738500105019415880571831033761522872896149390665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (389159370754350356305841782008864258564453541495525463849647468883622670777409201731786633507 : Int) * 1158411939206526758464366230694891000701967874738500105019415880571831033761522872896149390665 = (389159370754350356305841782008864258564453541495525463849647468883622670777409201731786633507 : Int) * 1158411939206526758464366230694891000701967874738500105019415880571831033761522872896149390665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G008082E0LogY ^ 2) * q11EdgeS005G008082E0LogH2)) = q11EdgeS005G008082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082E0LogY ^ 2) 1 4 q11EdgeS005G008082E0LogH2 q11EdgeS005G008082E0LogH1 q11EdgeS005G008082E0LogH2_exact hBridge32
theorem q11EdgeS005G008082E0LogH0_exact : hsum (q11EdgeS005G008082E0LogY ^ 2) 0 6 = q11EdgeS005G008082E0LogH0 := by
  have hBridge1 : q11EdgeS005G008082E0LogY = N3.frac (17628256601) (155067210073) := by simp only [q11EdgeS005G008082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (155067210073 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (155067210073 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (24045839639823912665329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17628256601 : Int) * (17628256601 : Int) * (24045839639823912665329 : Int) = (310755430790700073201 : Int) * 155067210073 * 155067210073 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogY) = N3.frac (310755430790700073201) (24045839639823912665329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082E0LogY ^ 2) = (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogY) := pow_two q11EdgeS005G008082E0LogY
  have hBridge8 : (q11EdgeS005G008082E0LogY ^ 2) = N3.frac (310755430790700073201) (24045839639823912665329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082E0LogH0 = N3.frac (27975921114922595516864016253815723537126526080943357811364286805919735523809327872059560122642192167911257681099692) (27854987727017589604577221254015363131666364883863106946332664476098518007889820825755681443292017307818759421753785) := by simp only [q11EdgeS005G008082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082E0LogH1 = N3.frac (389159370754350356305841782008864258564453541495525463849647468883622670777409201731786633507) (1158411939206526758464366230694891000701967874738500105019415880571831033761522872896149390665) := by simp only [q11EdgeS005G008082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (24045839639823912665329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1158411939206526758464366230694891000701967874738500105019415880571831033761522872896149390665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (27854987727017589604577221254015363131666364883863106946332664476098518007889820825755681443292017307818759421753785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (310755430790700073201 : Int) * (389159370754350356305841782008864258564453541495525463849647468883622670777409201731786633507 : Int) * (27854987727017589604577221254015363131666364883863106946332664476098518007889820825755681443292017307818759421753785 : Int) = (120933387905005912286794999800360405460161197080250865031622329821217515919507046303878679350174860092498259345907 : Int) * 24045839639823912665329 * 1158411939206526758464366230694891000701967874738500105019415880571831033761522872896149390665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082E0LogY ^ 2) * q11EdgeS005G008082E0LogH1) = N3.frac (120933387905005912286794999800360405460161197080250865031622329821217515919507046303878679350174860092498259345907) (27854987727017589604577221254015363131666364883863106946332664476098518007889820825755681443292017307818759421753785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (27854987727017589604577221254015363131666364883863106946332664476098518007889820825755681443292017307818759421753785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (27854987727017589604577221254015363131666364883863106946332664476098518007889820825755681443292017307818759421753785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 27854987727017589604577221254015363131666364883863106946332664476098518007889820825755681443292017307818759421753785 + (120933387905005912286794999800360405460161197080250865031622329821217515919507046303878679350174860092498259345907 : Int) * 1) * (27854987727017589604577221254015363131666364883863106946332664476098518007889820825755681443292017307818759421753785 : Int) = (27975921114922595516864016253815723537126526080943357811364286805919735523809327872059560122642192167911257681099692 : Int) * 1 * 27854987727017589604577221254015363131666364883863106946332664476098518007889820825755681443292017307818759421753785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G008082E0LogY ^ 2) * q11EdgeS005G008082E0LogH1)) = N3.frac (27975921114922595516864016253815723537126526080943357811364286805919735523809327872059560122642192167911257681099692) (27854987727017589604577221254015363131666364883863106946332664476098518007889820825755681443292017307818759421753785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27854987727017589604577221254015363131666364883863106946332664476098518007889820825755681443292017307818759421753785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (27854987727017589604577221254015363131666364883863106946332664476098518007889820825755681443292017307818759421753785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (27975921114922595516864016253815723537126526080943357811364286805919735523809327872059560122642192167911257681099692 : Int) * 27854987727017589604577221254015363131666364883863106946332664476098518007889820825755681443292017307818759421753785 = (27975921114922595516864016253815723537126526080943357811364286805919735523809327872059560122642192167911257681099692 : Int) * 27854987727017589604577221254015363131666364883863106946332664476098518007889820825755681443292017307818759421753785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G008082E0LogY ^ 2) * q11EdgeS005G008082E0LogH1)) = q11EdgeS005G008082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082E0LogY ^ 2) 0 5 q11EdgeS005G008082E0LogH1 q11EdgeS005G008082E0LogH0 q11EdgeS005G008082E0LogH1_exact hBridge32
theorem q11EdgeS005G008082E0LogP0_exact : (q11EdgeS005G008082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G008082E0LogP0 := by
  have hBridge1 : q11EdgeS005G008082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G008082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G008082E0LogP1_exact : (q11EdgeS005G008082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G008082E0LogP1 := by
  have hBridge1 : q11EdgeS005G008082E0LogP1 = N3.frac (310755430790700073201) (24045839639823912665329) := by simp only [q11EdgeS005G008082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082E0LogY = N3.frac (17628256601) (155067210073) := by simp only [q11EdgeS005G008082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (155067210073 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (155067210073 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (24045839639823912665329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (17628256601 : Int) * (17628256601 : Int) * (24045839639823912665329 : Int) = (310755430790700073201 : Int) * 155067210073 * 155067210073 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogY) = N3.frac (310755430790700073201) (24045839639823912665329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082E0LogY ^ 2) = (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogY) := pow_two q11EdgeS005G008082E0LogY
  have hBridge10 : (q11EdgeS005G008082E0LogY ^ 2) = N3.frac (310755430790700073201) (24045839639823912665329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (24045839639823912665329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (24045839639823912665329 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (310755430790700073201 : Int) * (24045839639823912665329 : Int) = (310755430790700073201 : Int) * 1 * 24045839639823912665329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082E0LogP0 * (q11EdgeS005G008082E0LogY ^ 2)) = N3.frac (310755430790700073201) (24045839639823912665329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24045839639823912665329 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (24045839639823912665329 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (310755430790700073201 : Int) * 24045839639823912665329 = (310755430790700073201 : Int) * 24045839639823912665329 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082E0LogP0 * (q11EdgeS005G008082E0LogY ^ 2)) = q11EdgeS005G008082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082E0LogY ^ 2) 0 q11EdgeS005G008082E0LogP0 q11EdgeS005G008082E0LogP1 q11EdgeS005G008082E0LogP0_exact hBridge19
theorem q11EdgeS005G008082E0LogP2_exact : (q11EdgeS005G008082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G008082E0LogP2 := by
  have hBridge1 : q11EdgeS005G008082E0LogP2 = N3.frac (96568937765913583122423068620066758386401) (578202403984126993975763250432551536758678241) := by simp only [q11EdgeS005G008082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082E0LogP1 = N3.frac (310755430790700073201) (24045839639823912665329) := by simp only [q11EdgeS005G008082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082E0LogY = N3.frac (17628256601) (155067210073) := by simp only [q11EdgeS005G008082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (155067210073 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (155067210073 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (24045839639823912665329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (17628256601 : Int) * (17628256601 : Int) * (24045839639823912665329 : Int) = (310755430790700073201 : Int) * 155067210073 * 155067210073 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogY) = N3.frac (310755430790700073201) (24045839639823912665329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082E0LogY ^ 2) = (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogY) := pow_two q11EdgeS005G008082E0LogY
  have hBridge10 : (q11EdgeS005G008082E0LogY ^ 2) = N3.frac (310755430790700073201) (24045839639823912665329) := hBridge9.trans hBridge8
  have hInt11 : (24045839639823912665329 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (24045839639823912665329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (578202403984126993975763250432551536758678241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (310755430790700073201 : Int) * (310755430790700073201 : Int) * (578202403984126993975763250432551536758678241 : Int) = (96568937765913583122423068620066758386401 : Int) * 24045839639823912665329 * 24045839639823912665329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082E0LogP1 * (q11EdgeS005G008082E0LogY ^ 2)) = N3.frac (96568937765913583122423068620066758386401) (578202403984126993975763250432551536758678241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (578202403984126993975763250432551536758678241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (578202403984126993975763250432551536758678241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (96568937765913583122423068620066758386401 : Int) * 578202403984126993975763250432551536758678241 = (96568937765913583122423068620066758386401 : Int) * 578202403984126993975763250432551536758678241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082E0LogP1 * (q11EdgeS005G008082E0LogY ^ 2)) = q11EdgeS005G008082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082E0LogY ^ 2) 1 q11EdgeS005G008082E0LogP1 q11EdgeS005G008082E0LogP2 q11EdgeS005G008082E0LogP1_exact hBridge19
theorem q11EdgeS005G008082E0LogP3_exact : (q11EdgeS005G008082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G008082E0LogP3 := by
  have hBridge1 : q11EdgeS005G008082E0LogP3 = N3.frac (30009321856446781026500006908488470633449980821064051342939601) (13903362285563000682318519452746319464593162873477592506013427406289) := by simp only [q11EdgeS005G008082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082E0LogP2 = N3.frac (96568937765913583122423068620066758386401) (578202403984126993975763250432551536758678241) := by simp only [q11EdgeS005G008082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082E0LogY = N3.frac (17628256601) (155067210073) := by simp only [q11EdgeS005G008082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (155067210073 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (155067210073 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (24045839639823912665329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (17628256601 : Int) * (17628256601 : Int) * (24045839639823912665329 : Int) = (310755430790700073201 : Int) * 155067210073 * 155067210073 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogY) = N3.frac (310755430790700073201) (24045839639823912665329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082E0LogY ^ 2) = (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogY) := pow_two q11EdgeS005G008082E0LogY
  have hBridge10 : (q11EdgeS005G008082E0LogY ^ 2) = N3.frac (310755430790700073201) (24045839639823912665329) := hBridge9.trans hBridge8
  have hInt11 : (578202403984126993975763250432551536758678241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (24045839639823912665329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13903362285563000682318519452746319464593162873477592506013427406289 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (96568937765913583122423068620066758386401 : Int) * (310755430790700073201 : Int) * (13903362285563000682318519452746319464593162873477592506013427406289 : Int) = (30009321856446781026500006908488470633449980821064051342939601 : Int) * 578202403984126993975763250432551536758678241 * 24045839639823912665329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082E0LogP2 * (q11EdgeS005G008082E0LogY ^ 2)) = N3.frac (30009321856446781026500006908488470633449980821064051342939601) (13903362285563000682318519452746319464593162873477592506013427406289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13903362285563000682318519452746319464593162873477592506013427406289 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13903362285563000682318519452746319464593162873477592506013427406289 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (30009321856446781026500006908488470633449980821064051342939601 : Int) * 13903362285563000682318519452746319464593162873477592506013427406289 = (30009321856446781026500006908488470633449980821064051342939601 : Int) * 13903362285563000682318519452746319464593162873477592506013427406289 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082E0LogP2 * (q11EdgeS005G008082E0LogY ^ 2)) = q11EdgeS005G008082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082E0LogY ^ 2) 2 q11EdgeS005G008082E0LogP2 q11EdgeS005G008082E0LogP3 q11EdgeS005G008082E0LogP2_exact hBridge19
theorem q11EdgeS005G008082E0LogP4_exact : (q11EdgeS005G008082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G008082E0LogP4 := by
  have hBridge1 : q11EdgeS005G008082E0LogP4 = N3.frac (9325559741236890698610690013264678725108960611674951007004664652355394865221732801) (334318019973023595516411610590156132958720887370418500727104150237180673524249025366854081) := by simp only [q11EdgeS005G008082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082E0LogP3 = N3.frac (30009321856446781026500006908488470633449980821064051342939601) (13903362285563000682318519452746319464593162873477592506013427406289) := by simp only [q11EdgeS005G008082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082E0LogY = N3.frac (17628256601) (155067210073) := by simp only [q11EdgeS005G008082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (155067210073 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (155067210073 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (24045839639823912665329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (17628256601 : Int) * (17628256601 : Int) * (24045839639823912665329 : Int) = (310755430790700073201 : Int) * 155067210073 * 155067210073 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogY) = N3.frac (310755430790700073201) (24045839639823912665329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082E0LogY ^ 2) = (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogY) := pow_two q11EdgeS005G008082E0LogY
  have hBridge10 : (q11EdgeS005G008082E0LogY ^ 2) = N3.frac (310755430790700073201) (24045839639823912665329) := hBridge9.trans hBridge8
  have hInt11 : (13903362285563000682318519452746319464593162873477592506013427406289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (24045839639823912665329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (334318019973023595516411610590156132958720887370418500727104150237180673524249025366854081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30009321856446781026500006908488470633449980821064051342939601 : Int) * (310755430790700073201 : Int) * (334318019973023595516411610590156132958720887370418500727104150237180673524249025366854081 : Int) = (9325559741236890698610690013264678725108960611674951007004664652355394865221732801 : Int) * 13903362285563000682318519452746319464593162873477592506013427406289 * 24045839639823912665329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082E0LogP3 * (q11EdgeS005G008082E0LogY ^ 2)) = N3.frac (9325559741236890698610690013264678725108960611674951007004664652355394865221732801) (334318019973023595516411610590156132958720887370418500727104150237180673524249025366854081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (334318019973023595516411610590156132958720887370418500727104150237180673524249025366854081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (334318019973023595516411610590156132958720887370418500727104150237180673524249025366854081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9325559741236890698610690013264678725108960611674951007004664652355394865221732801 : Int) * 334318019973023595516411610590156132958720887370418500727104150237180673524249025366854081 = (9325559741236890698610690013264678725108960611674951007004664652355394865221732801 : Int) * 334318019973023595516411610590156132958720887370418500727104150237180673524249025366854081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082E0LogP3 * (q11EdgeS005G008082E0LogY ^ 2)) = q11EdgeS005G008082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082E0LogY ^ 2) 3 q11EdgeS005G008082E0LogP3 q11EdgeS005G008082E0LogP4 q11EdgeS005G008082E0LogP3_exact hBridge19
theorem q11EdgeS005G008082E0LogP5_exact : (q11EdgeS005G008082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G008082E0LogP5 := by
  have hBridge1 : q11EdgeS005G008082E0LogP5 = N3.frac (2897968334752479470946073471341879563522587980665514932763077072505178248527639558917943084846762766001) (8038957496974773334654320708229542029340942246425139089850696818498850795927798218111307775841852036888530857649) := by simp only [q11EdgeS005G008082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082E0LogP4 = N3.frac (9325559741236890698610690013264678725108960611674951007004664652355394865221732801) (334318019973023595516411610590156132958720887370418500727104150237180673524249025366854081) := by simp only [q11EdgeS005G008082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082E0LogY = N3.frac (17628256601) (155067210073) := by simp only [q11EdgeS005G008082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (155067210073 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (155067210073 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (24045839639823912665329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (17628256601 : Int) * (17628256601 : Int) * (24045839639823912665329 : Int) = (310755430790700073201 : Int) * 155067210073 * 155067210073 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogY) = N3.frac (310755430790700073201) (24045839639823912665329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082E0LogY ^ 2) = (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogY) := pow_two q11EdgeS005G008082E0LogY
  have hBridge10 : (q11EdgeS005G008082E0LogY ^ 2) = N3.frac (310755430790700073201) (24045839639823912665329) := hBridge9.trans hBridge8
  have hInt11 : (334318019973023595516411610590156132958720887370418500727104150237180673524249025366854081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (24045839639823912665329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8038957496974773334654320708229542029340942246425139089850696818498850795927798218111307775841852036888530857649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9325559741236890698610690013264678725108960611674951007004664652355394865221732801 : Int) * (310755430790700073201 : Int) * (8038957496974773334654320708229542029340942246425139089850696818498850795927798218111307775841852036888530857649 : Int) = (2897968334752479470946073471341879563522587980665514932763077072505178248527639558917943084846762766001 : Int) * 334318019973023595516411610590156132958720887370418500727104150237180673524249025366854081 * 24045839639823912665329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082E0LogP4 * (q11EdgeS005G008082E0LogY ^ 2)) = N3.frac (2897968334752479470946073471341879563522587980665514932763077072505178248527639558917943084846762766001) (8038957496974773334654320708229542029340942246425139089850696818498850795927798218111307775841852036888530857649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8038957496974773334654320708229542029340942246425139089850696818498850795927798218111307775841852036888530857649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8038957496974773334654320708229542029340942246425139089850696818498850795927798218111307775841852036888530857649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2897968334752479470946073471341879563522587980665514932763077072505178248527639558917943084846762766001 : Int) * 8038957496974773334654320708229542029340942246425139089850696818498850795927798218111307775841852036888530857649 = (2897968334752479470946073471341879563522587980665514932763077072505178248527639558917943084846762766001 : Int) * 8038957496974773334654320708229542029340942246425139089850696818498850795927798218111307775841852036888530857649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082E0LogP4 * (q11EdgeS005G008082E0LogY ^ 2)) = q11EdgeS005G008082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082E0LogY ^ 2) 4 q11EdgeS005G008082E0LogP4 q11EdgeS005G008082E0LogP5 q11EdgeS005G008082E0LogP4_exact hBridge19
theorem q11EdgeS005G008082E0LogP6_exact : (q11EdgeS005G008082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G008082E0LogP6 := by
  have hBridge1 : q11EdgeS005G008082E0LogP6 = N3.frac (900559398283814475982985158291748507284222489218780024831396533821611478267702723578913307755243196997317208374871934039201) (193303482843615626131270109200995153895526291032830638820336661219619287773064638887050817519793516773774828709831467635707649876751521) := by simp only [q11EdgeS005G008082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082E0LogP5 = N3.frac (2897968334752479470946073471341879563522587980665514932763077072505178248527639558917943084846762766001) (8038957496974773334654320708229542029340942246425139089850696818498850795927798218111307775841852036888530857649) := by simp only [q11EdgeS005G008082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082E0LogY = N3.frac (17628256601) (155067210073) := by simp only [q11EdgeS005G008082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (155067210073 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (155067210073 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (24045839639823912665329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (17628256601 : Int) * (17628256601 : Int) * (24045839639823912665329 : Int) = (310755430790700073201 : Int) * 155067210073 * 155067210073 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogY) = N3.frac (310755430790700073201) (24045839639823912665329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082E0LogY ^ 2) = (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogY) := pow_two q11EdgeS005G008082E0LogY
  have hBridge10 : (q11EdgeS005G008082E0LogY ^ 2) = N3.frac (310755430790700073201) (24045839639823912665329) := hBridge9.trans hBridge8
  have hInt11 : (8038957496974773334654320708229542029340942246425139089850696818498850795927798218111307775841852036888530857649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (24045839639823912665329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (193303482843615626131270109200995153895526291032830638820336661219619287773064638887050817519793516773774828709831467635707649876751521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2897968334752479470946073471341879563522587980665514932763077072505178248527639558917943084846762766001 : Int) * (310755430790700073201 : Int) * (193303482843615626131270109200995153895526291032830638820336661219619287773064638887050817519793516773774828709831467635707649876751521 : Int) = (900559398283814475982985158291748507284222489218780024831396533821611478267702723578913307755243196997317208374871934039201 : Int) * 8038957496974773334654320708229542029340942246425139089850696818498850795927798218111307775841852036888530857649 * 24045839639823912665329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082E0LogP5 * (q11EdgeS005G008082E0LogY ^ 2)) = N3.frac (900559398283814475982985158291748507284222489218780024831396533821611478267702723578913307755243196997317208374871934039201) (193303482843615626131270109200995153895526291032830638820336661219619287773064638887050817519793516773774828709831467635707649876751521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (193303482843615626131270109200995153895526291032830638820336661219619287773064638887050817519793516773774828709831467635707649876751521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (193303482843615626131270109200995153895526291032830638820336661219619287773064638887050817519793516773774828709831467635707649876751521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (900559398283814475982985158291748507284222489218780024831396533821611478267702723578913307755243196997317208374871934039201 : Int) * 193303482843615626131270109200995153895526291032830638820336661219619287773064638887050817519793516773774828709831467635707649876751521 = (900559398283814475982985158291748507284222489218780024831396533821611478267702723578913307755243196997317208374871934039201 : Int) * 193303482843615626131270109200995153895526291032830638820336661219619287773064638887050817519793516773774828709831467635707649876751521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082E0LogP5 * (q11EdgeS005G008082E0LogY ^ 2)) = q11EdgeS005G008082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082E0LogY ^ 2) 5 q11EdgeS005G008082E0LogP5 q11EdgeS005G008082E0LogP6 q11EdgeS005G008082E0LogP5_exact hBridge19
def q11EdgeS005G008082E0LogPositive : QI := ⟨((253299186373 : Rat) / 274877906944), ((126649593187 : Rat) / 137438953472)⟩
theorem q11EdgeS005G008082E0LogPositive_exact : logPos q11EdgeS005G008082E0LogArgument q11EdgeS005G008082E0LogK = q11EdgeS005G008082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G008082E0LogArgument q11EdgeS005G008082E0LogK q11EdgeS005G008082E0LogDown q11EdgeS005G008082E0LogUp q11EdgeS005G008082E0LogY q11EdgeS005G008082E0LogH0 q11EdgeS005G008082E0LogP6 q11EdgeS005G008082E0LogPositive
    q11EdgeS005G008082E0LogDown_exact q11EdgeS005G008082E0LogUp_exact q11EdgeS005G008082E0LogY_exact q11EdgeS005G008082E0LogH0_exact q11EdgeS005G008082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082E0LogDown = N3.frac (86347733337) (68719476736) := by simp only [q11EdgeS005G008082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G008082E0LogUp = N3.frac (1381563733393) (1099511627776) := by simp only [q11EdgeS005G008082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G008082E0LogY = N3.frac (17628256601) (155067210073) := by simp only [q11EdgeS005G008082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G008082E0LogH0 = N3.frac (27975921114922595516864016253815723537126526080943357811364286805919735523809327872059560122642192167911257681099692) (27854987727017589604577221254015363131666364883863106946332664476098518007889820825755681443292017307818759421753785) := by simp only [q11EdgeS005G008082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G008082E0LogP6 = N3.frac (900559398283814475982985158291748507284222489218780024831396533821611478267702723578913307755243196997317208374871934039201) (193303482843615626131270109200995153895526291032830638820336661219619287773064638887050817519793516773774828709831467635707649876751521) := by simp only [q11EdgeS005G008082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 68719476736 < (86347733337 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G008082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (155067210073 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 155067210073 ≤ (17628256601 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G008082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (155067210073 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27854987727017589604577221254015363131666364883863106946332664476098518007889820825755681443292017307818759421753785 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4319395233446273344979076970547000809507487361994270652621432819256993379373424317425786583340231084555483472663342184677876305 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17628256601 : Int) * (27975921114922595516864016253815723537126526080943357811364286805919735523809327872059560122642192167911257681099692 : Int) * (4319395233446273344979076970547000809507487361994270652621432819256993379373424317425786583340231084555483472663342184677876305 : Int) = (493166716063189524024211101345698319880941751958588407645287401702111783623765976726007224197123593645092128599057598438066892 : Int) * 155067210073 * 27854987727017589604577221254015363131666364883863106946332664476098518007889820825755681443292017307818759421753785 := by decide +kernel
  have hBridge21 : (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogH0) = N3.frac (493166716063189524024211101345698319880941751958588407645287401702111783623765976726007224197123593645092128599057598438066892) (4319395233446273344979076970547000809507487361994270652621432819256993379373424317425786583340231084555483472663342184677876305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (4319395233446273344979076970547000809507487361994270652621432819256993379373424317425786583340231084555483472663342184677876305 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4319395233446273344979076970547000809507487361994270652621432819256993379373424317425786583340231084555483472663342184677876305 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (493166716063189524024211101345698319880941751958588407645287401702111783623765976726007224197123593645092128599057598438066892 : Int) * (4319395233446273344979076970547000809507487361994270652621432819256993379373424317425786583340231084555483472663342184677876305 : Int) = (986333432126379048048422202691396639761883503917176815290574803404223567247531953452014448394247187290184257198115196876133784 : Int) * 1 * 4319395233446273344979076970547000809507487361994270652621432819256993379373424317425786583340231084555483472663342184677876305 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogH0)) = N3.frac (986333432126379048048422202691396639761883503917176815290574803404223567247531953452014448394247187290184257198115196876133784) (4319395233446273344979076970547000809507487361994270652621432819256993379373424317425786583340231084555483472663342184677876305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (155067210073 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (193303482843615626131270109200995153895526291032830638820336661219619287773064638887050817519793516773774828709831467635707649876751521 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (29975031781953495704163090297776365709772539666482484809783933949926136486188454709306194039768210101142390580747027752292178779451360665729271033 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17628256601 : Int) * (900559398283814475982985158291748507284222489218780024831396533821611478267702723578913307755243196997317208374871934039201 : Int) * (29975031781953495704163090297776365709772539666482484809783933949926136486188454709306194039768210101142390580747027752292178779451360665729271033 : Int) = (15875292157389240607706414080341545507364991678723610305901009859389342298229998582035656861843110379828300457825228653756181621015801 : Int) * 155067210073 * 193303482843615626131270109200995153895526291032830638820336661219619287773064638887050817519793516773774828709831467635707649876751521 := by decide +kernel
  have hBridge31 : (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogP6) = N3.frac (15875292157389240607706414080341545507364991678723610305901009859389342298229998582035656861843110379828300457825228653756181621015801) (29975031781953495704163090297776365709772539666482484809783933949926136486188454709306194039768210101142390580747027752292178779451360665729271033) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (155067210073 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (155067210073 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (24045839639823912665329 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (17628256601 : Int) * (17628256601 : Int) * (24045839639823912665329 : Int) = (310755430790700073201 : Int) * 155067210073 * 155067210073 := by decide +kernel
  have hBridge36 : (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogY) = N3.frac (310755430790700073201) (24045839639823912665329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G008082E0LogY ^ 2) = (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogY) := pow_two q11EdgeS005G008082E0LogY
  have hBridge38 : (q11EdgeS005G008082E0LogY ^ 2) = N3.frac (310755430790700073201) (24045839639823912665329) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (24045839639823912665329 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (24045839639823912665329 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 24045839639823912665329 - (310755430790700073201 : Int) * 1) * (24045839639823912665329 : Int) = (23735084209033212592128 : Int) * 1 * 24045839639823912665329 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G008082E0LogY ^ 2)) = N3.frac (23735084209033212592128) (24045839639823912665329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (29975031781953495704163090297776365709772539666482484809783933949926136486188454709306194039768210101142390580747027752292178779451360665729271033 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (24045839639823912665329 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (29587650677617307195508969021481692734824841489142031202834956699324493706724573014692674335844190690373983645378581418030255774977711544526176256 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (23735084209033212592128 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (15875292157389240607706414080341545507364991678723610305901009859389342298229998582035656861843110379828300457825228653756181621015801 : Int) * 24045839639823912665329 * (29587650677617307195508969021481692734824841489142031202834956699324493706724573014692674335844190690373983645378581418030255774977711544526176256 : Int) = (15875292157389240607706414080341545507364991678723610305901009859389342298229998582035656861843110379828300457825228653756181621015801 : Int) * 29975031781953495704163090297776365709772539666482484809783933949926136486188454709306194039768210101142390580747027752292178779451360665729271033 * (23735084209033212592128 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogP6) / ((1 : Rat) - (q11EdgeS005G008082E0LogY ^ 2))) = N3.frac (15875292157389240607706414080341545507364991678723610305901009859389342298229998582035656861843110379828300457825228653756181621015801) (29587650677617307195508969021481692734824841489142031202834956699324493706724573014692674335844190690373983645378581418030255774977711544526176256) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (29587650677617307195508969021481692734824841489142031202834956699324493706724573014692674335844190690373983645378581418030255774977711544526176256 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (14793825338808653597754484510740846367412420744571015601417478349662246853362286507346337167922095345186991822689290709015127887488855772263088128 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (15875292157389240607706414080341545507364991678723610305901009859389342298229998582035656861843110379828300457825228653756181621015801 : Int) * (14793825338808653597754484510740846367412420744571015601417478349662246853362286507346337167922095345186991822689290709015127887488855772263088128 : Int) = (15875292157389240607706414080341545507364991678723610305901009859389342298229998582035656861843110379828300457825228653756181621015801 : Int) * 1 * 29587650677617307195508969021481692734824841489142031202834956699324493706724573014692674335844190690373983645378581418030255774977711544526176256 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogP6) / ((1 : Rat) - (q11EdgeS005G008082E0LogY ^ 2)))) = N3.frac (15875292157389240607706414080341545507364991678723610305901009859389342298229998582035656861843110379828300457825228653756181621015801) (14793825338808653597754484510740846367412420744571015601417478349662246853362286507346337167922095345186991822689290709015127887488855772263088128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G008082E0LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G008082E0LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G008082E0LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G008082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1381563733393 : Int) * 68719476736 - (86347733337 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge70 : (q11EdgeS005G008082E0LogUp - q11EdgeS005G008082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1381563733392 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (86347733337 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 68719476736 * (1381563733392 : Int) = (1 : Int) * 1099511627776 * (86347733337 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G008082E0LogUp - q11EdgeS005G008082E0LogDown) / q11EdgeS005G008082E0LogDown) = N3.frac (1) (1381563733392) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4319395233446273344979076970547000809507487361994270652621432819256993379373424317425786583340231084555483472663342184677876305 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (14793825338808653597754484510740846367412420744571015601417478349662246853362286507346337167922095345186991822689290709015127887488855772263088128 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (5695622755441331635135476536635225851453781986659841006545729164619965038544480305328339809650006707896991851735376922970824236683209472321288929280 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((986333432126379048048422202691396639761883503917176815290574803404223567247531953452014448394247187290184257198115196876133784 : Int) * 14793825338808653597754484510740846367412420744571015601417478349662246853362286507346337167922095345186991822689290709015127887488855772263088128 - (15875292157389240607706414080341545507364991678723610305901009859389342298229998582035656861843110379828300457825228653756181621015801 : Int) * 4319395233446273344979076970547000809507487361994270652621432819256993379373424317425786583340231084555483472663342184677876305) * (5695622755441331635135476536635225851453781986659841006545729164619965038544480305328339809650006707896991851735376922970824236683209472321288929280 : Int) = (1300594837199685308389737469562584299777950248000400825777073879291804227294728632429256374529626864274212563620236032615400439952416220470661875079 : Int) * 4319395233446273344979076970547000809507487361994270652621432819256993379373424317425786583340231084555483472663342184677876305 * 14793825338808653597754484510740846367412420744571015601417478349662246853362286507346337167922095345186991822689290709015127887488855772263088128 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogP6) / ((1 : Rat) - (q11EdgeS005G008082E0LogY ^ 2))))) = N3.frac (1300594837199685308389737469562584299777950248000400825777073879291804227294728632429256374529626864274212563620236032615400439952416220470661875079) (5695622755441331635135476536635225851453781986659841006545729164619965038544480305328339809650006707896991851735376922970824236683209472321288929280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G008082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5695622755441331635135476536635225851453781986659841006545729164619965038544480305328339809650006707896991851735376922970824236683209472321288929280 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (543176913780339396966502813018343529839876364389404392866681019269939903120468168766817074742317839421939072774446193978388236683197924835328000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((1300594837199685308389737469562584299777950248000400825777073879291804227294728632429256374529626864274212563620236032615400439952416220470661875079 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 5695622755441331635135476536635225851453781986659841006545729164619965038544480305328339809650006707896991851735376922970824236683209472321288929280) * (543176913780339396966502813018343529839876364389404392866681019269939903120468168766817074742317839421939072774446193978388236683197924835328000000000000000000000 : Int) = (500535935560885546955755664035215639629000969681018111468097041085258656015723582587875885348778311665295418230352143554038801328950402415519134536954961504168151 : Int) * 5695622755441331635135476536635225851453781986659841006545729164619965038544480305328339809650006707896991851735376922970824236683209472321288929280 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogP6) / ((1 : Rat) - (q11EdgeS005G008082E0LogY ^ 2))))) + ((q11EdgeS005G008082E0LogK : Rat) * L2.lo)) = N3.frac (500535935560885546955755664035215639629000969681018111468097041085258656015723582587875885348778311665295418230352143554038801328950402415519134536954961504168151) (543176913780339396966502813018343529839876364389404392866681019269939903120468168766817074742317839421939072774446193978388236683197924835328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4319395233446273344979076970547000809507487361994270652621432819256993379373424317425786583340231084555483472663342184677876305 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (14793825338808653597754484510740846367412420744571015601417478349662246853362286507346337167922095345186991822689290709015127887488855772263088128 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1898540918480443878378492178878408617151260662219947002181909721539988346181493435109446603216668902632330617245125640990274745561069824107096309760 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((986333432126379048048422202691396639761883503917176815290574803404223567247531953452014448394247187290184257198115196876133784 : Int) * 14793825338808653597754484510740846367412420744571015601417478349662246853362286507346337167922095345186991822689290709015127887488855772263088128 + (15875292157389240607706414080341545507364991678723610305901009859389342298229998582035656861843110379828300457825228653756181621015801 : Int) * 4319395233446273344979076970547000809507487361994270652621432819256993379373424317425786583340231084555483472663342184677876305) * (1898540918480443878378492178878408617151260662219947002181909721539988346181493435109446603216668902632330617245125640990274745561069824107096309760 : Int) = (433531612403969761116975728276839412873271079347023956456563686409116001628819475332964491145931440019277252870901274655975288671936160106281347283 : Int) * 4319395233446273344979076970547000809507487361994270652621432819256993379373424317425786583340231084555483472663342184677876305 * 14793825338808653597754484510740846367412420744571015601417478349662246853362286507346337167922095345186991822689290709015127887488855772263088128 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogP6) / ((1 : Rat) - (q11EdgeS005G008082E0LogY ^ 2))))) = N3.frac (433531612403969761116975728276839412873271079347023956456563686409116001628819475332964491145931440019277252870901274655975288671936160106281347283) (1898540918480443878378492178878408617151260662219947002181909721539988346181493435109446603216668902632330617245125640990274745561069824107096309760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1898540918480443878378492178878408617151260662219947002181909721539988346181493435109446603216668902632330617245125640990274745561069824107096309760 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1381563733392 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (5695622755441331635135476536635225851453781986659841006545729164619965038544480305328339809650006707896991851735376922970824236683209472321288929280 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((433531612403969761116975728276839412873271079347023956456563686409116001628819475332964491145931440019277252870901274655975288671936160106281347283 : Int) * 1381563733392 + (1 : Int) * 1898540918480443878378492178878408617151260662219947002181909721539988346181493435109446603216668902632330617245125640990274745561069824107096309760) * (5695622755441331635135476536635225851453781986659841006545729164619965038544480305328339809650006707896991851735376922970824236683209472321288929280 : Int) = (1300594837216031874743404969139354163373761265531676354722335216070099478359207285017492890863322070342836618823647915570716435949419296102112557689 : Int) * 1898540918480443878378492178878408617151260662219947002181909721539988346181493435109446603216668902632330617245125640990274745561069824107096309760 * 1381563733392 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogP6) / ((1 : Rat) - (q11EdgeS005G008082E0LogY ^ 2))))) + ((q11EdgeS005G008082E0LogUp - q11EdgeS005G008082E0LogDown) / q11EdgeS005G008082E0LogDown)) = N3.frac (1300594837216031874743404969139354163373761265531676354722335216070099478359207285017492890863322070342836618823647915570716435949419296102112557689) (5695622755441331635135476536635225851453781986659841006545729164619965038544480305328339809650006707896991851735376922970824236683209472321288929280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G008082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5695622755441331635135476536635225851453781986659841006545729164619965038544480305328339809650006707896991851735376922970824236683209472321288929280 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (543176913780339396966502813018343529839876364389404392866681019269939903120468168766817074742317839421939072774446193978388236683197924835328000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((1300594837216031874743404969139354163373761265531676354722335216070099478359207285017492890863322070342836618823647915570716435949419296102112557689 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 5695622755441331635135476536635225851453781986659841006545729164619965038544480305328339809650006707896991851735376922970824236683209472321288929280) * (543176913780339396966502813018343529839876364389404392866681019269939903120468168766817074742317839421939072774446193978388236683197924835328000000000000000000000 : Int) = (500535935562444477005591166882144350111688585463556597452586016492377938935705003272009079449371848650116012542358320470467652251414625567147772503748327886034729 : Int) * 5695622755441331635135476536635225851453781986659841006545729164619965038544480305328339809650006707896991851735376922970824236683209472321288929280 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogP6) / ((1 : Rat) - (q11EdgeS005G008082E0LogY ^ 2))))) + ((q11EdgeS005G008082E0LogUp - q11EdgeS005G008082E0LogDown) / q11EdgeS005G008082E0LogDown)) + ((q11EdgeS005G008082E0LogK : Rat) * L2.hi)) = N3.frac (500535935562444477005591166882144350111688585463556597452586016492377938935705003272009079449371848650116012542358320470467652251414625567147772503748327886034729) (543176913780339396966502813018343529839876364389404392866681019269939903120468168766817074742317839421939072774446193978388236683197924835328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (543176913780339396966502813018343529839876364389404392866681019269939903120468168766817074742317839421939072774446193978388236683197924835328000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1013196745492 : Int) * 543176913780339396966502813018343529839876364389404392866681019269939903120468168766817074742317839421939072774446193978388236683197924835328000000000000000000000 ≤ (500535935560885546955755664035215639629000969681018111468097041085258656015723582587875885348778311665295418230352143554038801328950402415519134536954961504168151 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (500535935560885546955755664035215639629000969681018111468097041085258656015723582587875885348778311665295418230352143554038801328950402415519134536954961504168151 : Int) * 1099511627776 < ((1013196745492 : Int)+1) * 543176913780339396966502813018343529839876364389404392866681019269939903120468168766817074742317839421939072774446193978388236683197924835328000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogP6) / ((1 : Rat) - (q11EdgeS005G008082E0LogY ^ 2))))) + ((q11EdgeS005G008082E0LogK : Rat) * L2.lo))) = N3.frac (1013196745492) 1099511627776 := root129_rdn_cert (1013196745492 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (543176913780339396966502813018343529839876364389404392866681019269939903120468168766817074742317839421939072774446193978388236683197924835328000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1013196745496 : Int)-1) * 543176913780339396966502813018343529839876364389404392866681019269939903120468168766817074742317839421939072774446193978388236683197924835328000000000000000000000 < (500535935562444477005591166882144350111688585463556597452586016492377938935705003272009079449371848650116012542358320470467652251414625567147772503748327886034729 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (500535935562444477005591166882144350111688585463556597452586016492377938935705003272009079449371848650116012542358320470467652251414625567147772503748327886034729 : Int) * 1099511627776 ≤ (1013196745496 : Int) * 543176913780339396966502813018343529839876364389404392866681019269939903120468168766817074742317839421939072774446193978388236683197924835328000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogP6) / ((1 : Rat) - (q11EdgeS005G008082E0LogY ^ 2))))) + ((q11EdgeS005G008082E0LogUp - q11EdgeS005G008082E0LogDown) / q11EdgeS005G008082E0LogDown)) + ((q11EdgeS005G008082E0LogK : Rat) * L2.hi))) = N3.frac (1013196745496) 1099511627776 := root129_rup_cert (1013196745496 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G008082E0LogPositive.lo = N3.frac (253299186373) (274877906944) := by simp only [q11EdgeS005G008082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G008082E0LogPositive.hi = N3.frac (126649593187) (137438953472) := by simp only [q11EdgeS005G008082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1013196745492 : Int) * 274877906944 = (253299186373 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogP6) / ((1 : Rat) - (q11EdgeS005G008082E0LogY ^ 2))))) + ((q11EdgeS005G008082E0LogK : Rat) * L2.lo))) = q11EdgeS005G008082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1013196745496 : Int) * 137438953472 = (126649593187 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082E0LogY * q11EdgeS005G008082E0LogP6) / ((1 : Rat) - (q11EdgeS005G008082E0LogY ^ 2))))) + ((q11EdgeS005G008082E0LogUp - q11EdgeS005G008082E0LogDown) / q11EdgeS005G008082E0LogDown)) + ((q11EdgeS005G008082E0LogK : Rat) * L2.hi))) = q11EdgeS005G008082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G008082E0LogValue : QI := ⟨((253299186373 : Rat) / 274877906944), ((126649593187 : Rat) / 137438953472)⟩
theorem q11EdgeS005G008082E0LogValue_exact : logI q11EdgeS005G008082E0LogArgument = q11EdgeS005G008082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G008082E0LogArgument q11EdgeS005G008082E0LogK q11EdgeS005G008082E0LogPositive q11EdgeS005G008082E0LogValue q11EdgeS005G008082E0LogK_exact q11EdgeS005G008082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082E0LogArgument = N3.frac (16506814620310293505508012206810439202274481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (6568439143957869066222210014274762025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 6568439143957869066222210014274762025000000 < (16506814620310293505508012206810439202274481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G008082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082E0LogPositive.lo = N3.frac (253299186373) (274877906944) := by simp only [q11EdgeS005G008082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G008082E0LogPositive.hi = N3.frac (126649593187) (137438953472) := by simp only [q11EdgeS005G008082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G008082E0LogValue.lo = N3.frac (253299186373) (274877906944) := by simp only [q11EdgeS005G008082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G008082E0LogValue.hi = N3.frac (126649593187) (137438953472) := by simp only [q11EdgeS005G008082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (253299186373 : Int) * 274877906944 = (253299186373 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G008082E0LogPositive.lo = q11EdgeS005G008082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (126649593187 : Int) * 137438953472 = (126649593187 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G008082E0LogPositive.hi = q11EdgeS005G008082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G008082E0AtanMagnitude : Rat := ((2810802925942727440441 : Rat) / 2933632821575000000000)
def q11EdgeS005G008082E0AtanReduced : Rat := ((2810802925942727440441 : Rat) / 2933632821575000000000)
def q11EdgeS005G008082E0AtanRatio : Rat := ((2442313239045909761764 : Rat) / 20166940064128182321323)
def q11EdgeS005G008082E0AtanDown : Rat := ((133156135559 : Rat) / 1099511627776)
def q11EdgeS005G008082E0AtanUp : Rat := ((16644516945 : Rat) / 137438953472)
def q11EdgeS005G008082E0AtanIndex : Nat := 3
theorem q11EdgeS005G008082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G008082E0AtanArgument = q11EdgeS005G008082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G008082E0AtanArgument = N3.frac (2810802925942727440441) (2933632821575000000000) := by simp only [q11EdgeS005G008082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 2933632821575000000000 ≤ (2810802925942727440441 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G008082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G008082E0AtanMagnitude = N3.frac (2810802925942727440441) (2933632821575000000000) := by simp only [q11EdgeS005G008082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2810802925942727440441 : Int) * 2933632821575000000000 = (2810802925942727440441 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G008082E0AtanArgument = q11EdgeS005G008082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G008082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G008082E0AtanMagnitude = q11EdgeS005G008082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G008082E0AtanMagnitude = N3.frac (2810802925942727440441) (2933632821575000000000) := by simp only [q11EdgeS005G008082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (2810802925942727440441 : Int) * 1 ≤ (1 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G008082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G008082E0AtanReduced = N3.frac (2810802925942727440441) (2933632821575000000000) := by simp only [q11EdgeS005G008082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2810802925942727440441 : Int) * 2933632821575000000000 = (2810802925942727440441 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G008082E0AtanMagnitude = q11EdgeS005G008082E0AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G008082E0AtanIndex_exact : atIdx q11EdgeS005G008082E0AtanReduced = q11EdgeS005G008082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G008082E0AtanReduced = N3.frac (2810802925942727440441) (2933632821575000000000) := by simp only [q11EdgeS005G008082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 2933632821575000000000 ≤ (2810802925942727440441 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G008082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (3 : Int) * 2933632821575000000000 ≤ (2810802925942727440441 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G008082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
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
  have hInt36 : (5 : Int) * 2933632821575000000000 ≤ (2810802925942727440441 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G008082E0AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G008082E0AtanIndex]
theorem q11EdgeS005G008082E0AtanRatio_exact : (q11EdgeS005G008082E0AtanReduced - (q11EdgeS005G008082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G008082E0AtanReduced * ((q11EdgeS005G008082E0AtanIndex : Rat) / 4)) = q11EdgeS005G008082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G008082E0AtanReduced = N3.frac (2810802925942727440441) (2933632821575000000000) := by simp only [q11EdgeS005G008082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G008082E0AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G008082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G008082E0AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G008082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((2810802925942727440441 : Int) * 4 - (3 : Int) * 2933632821575000000000) * (2933632821575000000000 : Int) = (610578309761477440441 : Int) * 2933632821575000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G008082E0AtanReduced - ((q11EdgeS005G008082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (610578309761477440441) (2933632821575000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11734531286300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2810802925942727440441 : Int) * (3 : Int) * (11734531286300000000000 : Int) = (8432408777828182321323 : Int) * 2933632821575000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082E0AtanReduced * ((q11EdgeS005G008082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (8432408777828182321323) (11734531286300000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11734531286300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11734531286300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 11734531286300000000000 + (8432408777828182321323 : Int) * 1) * (11734531286300000000000 : Int) = (20166940064128182321323 : Int) * 1 * 11734531286300000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G008082E0AtanReduced * ((q11EdgeS005G008082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (20166940064128182321323) (11734531286300000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (11734531286300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (20166940064128182321323 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (20166940064128182321323 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (610578309761477440441 : Int) * 11734531286300000000000 * (20166940064128182321323 : Int) = (2442313239045909761764 : Int) * 2933632821575000000000 * (20166940064128182321323 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G008082E0AtanReduced - ((q11EdgeS005G008082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G008082E0AtanReduced * ((q11EdgeS005G008082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2442313239045909761764) (20166940064128182321323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G008082E0AtanRatio = N3.frac (2442313239045909761764) (20166940064128182321323) := by simp only [q11EdgeS005G008082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (20166940064128182321323 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (20166940064128182321323 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (2442313239045909761764 : Int) * 20166940064128182321323 = (2442313239045909761764 : Int) * 20166940064128182321323 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G008082E0AtanReduced - ((q11EdgeS005G008082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G008082E0AtanReduced * ((q11EdgeS005G008082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G008082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G008082E0AtanDown_exact : rdn q11EdgeS005G008082E0AtanRatio = q11EdgeS005G008082E0AtanDown := by
  have hBridge1 : q11EdgeS005G008082E0AtanRatio = N3.frac (2442313239045909761764) (20166940064128182321323) := by simp only [q11EdgeS005G008082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (20166940064128182321323 : Nat) := by decide +kernel
  have hInt3 : (133156135559 : Int) * 20166940064128182321323 ≤ (2442313239045909761764 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2442313239045909761764 : Int) * 1099511627776 < ((133156135559 : Int)+1) * 20166940064128182321323 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G008082E0AtanRatio) = N3.frac (133156135559) 1099511627776 := root129_rdn_cert (133156135559 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G008082E0AtanDown = N3.frac (133156135559) (1099511627776) := by simp only [q11EdgeS005G008082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (133156135559 : Int) * 1099511627776 = (133156135559 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G008082E0AtanRatio) = q11EdgeS005G008082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G008082E0AtanUp_exact : rup q11EdgeS005G008082E0AtanRatio = q11EdgeS005G008082E0AtanUp := by
  have hBridge1 : q11EdgeS005G008082E0AtanRatio = N3.frac (2442313239045909761764) (20166940064128182321323) := by simp only [q11EdgeS005G008082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (20166940064128182321323 : Nat) := by decide +kernel
  have hInt3 : ((133156135560 : Int)-1) * 20166940064128182321323 < (2442313239045909761764 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2442313239045909761764 : Int) * 1099511627776 ≤ (133156135560 : Int) * 20166940064128182321323 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G008082E0AtanRatio) = N3.frac (133156135560) 1099511627776 := root129_rup_cert (133156135560 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G008082E0AtanUp = N3.frac (16644516945) (137438953472) := by simp only [q11EdgeS005G008082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (133156135560 : Int) * 137438953472 = (16644516945 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G008082E0AtanRatio) = q11EdgeS005G008082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G008082E0AtanH0 : Rat := ((8904134330572559126153314814106945550324088164885504452008073338903312546058867153451505585075924373695830659384578155734133 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G008082E0AtanH1 : Rat := ((2445580157206802589624328316000265866351496449206289726973259882725548459798749078384074700855649147 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G008082E0AtanH2 : Rat := ((1211742528114112721615680251604797302375187949176829004855444717862788313493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G008082E0AtanH3 : Rat := ((143057978156139985844953571271052250166557394757855 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G008082E0AtanH4 : Rat := ((13138609007827859863585607 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G008082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G008082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G008082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G008082E0AtanP1 : Rat := ((17730556437006784242481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G008082E0AtanP2 : Rat := ((314372631565882711757383372826340041005035361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G008082E0AtanP3 : Rat := ((5574001686229223884698822366386202215636005186533106399831003370641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G008082E0AtanP4 : Rat := ((98830151477658235185389732648030683719017344028573529499949106755038105830404956860400321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G008082E0AtanP5 : Rat := ((1752313578452548771264430206477793704522506070865945937936066466164606730928959371756226628993181577244394236401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G008082E0AtanP6 : Rat := ((31069494798086231235617954534218820764770642275597151861472874923003105826227781052726466834288858107793085919101138265534703220750881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G008082E0AtanH6_exact : hsum (-q11EdgeS005G008082E0AtanDown ^ 2) 6 0 = q11EdgeS005G008082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G008082E0AtanDown = N3.frac (133156135559) (1099511627776) := by simp only [q11EdgeS005G008082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (133156135559 : Int) * (133156135559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17730556437006784242481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanDown) = N3.frac (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082E0AtanDown ^ 2) = (q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanDown) := pow_two q11EdgeS005G008082E0AtanDown
  have hBridge8 : (q11EdgeS005G008082E0AtanDown ^ 2) = N3.frac (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082E0AtanDown ^ 2)) = N3.frac (-17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G008082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G008082E0AtanH5_exact : hsum (-q11EdgeS005G008082E0AtanDown ^ 2) 5 1 = q11EdgeS005G008082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G008082E0AtanDown = N3.frac (133156135559) (1099511627776) := by simp only [q11EdgeS005G008082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (133156135559 : Int) * (133156135559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17730556437006784242481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanDown) = N3.frac (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082E0AtanDown ^ 2) = (q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanDown) := pow_two q11EdgeS005G008082E0AtanDown
  have hBridge8 : (q11EdgeS005G008082E0AtanDown ^ 2) = N3.frac (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082E0AtanDown ^ 2)) = N3.frac (-17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-17730556437006784242481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G008082E0AtanDown ^ 2)) * q11EdgeS005G008082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G008082E0AtanDown ^ 2)) * q11EdgeS005G008082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G008082E0AtanDown ^ 2)) * q11EdgeS005G008082E0AtanH6)) = q11EdgeS005G008082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082E0AtanDown ^ 2) 5 0 q11EdgeS005G008082E0AtanH6 q11EdgeS005G008082E0AtanH5 q11EdgeS005G008082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bd1b76b00b3b8760 : q11EdgeS005G008082E0AtanH4 = N3.frac (13138609007827859863585607) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G008082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082E0AtanH4_exact : hsum (-q11EdgeS005G008082E0AtanDown ^ 2) 4 2 = q11EdgeS005G008082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G008082E0AtanDown = N3.frac (133156135559) (1099511627776) := by simp only [q11EdgeS005G008082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (133156135559 : Int) * (133156135559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17730556437006784242481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanDown) = N3.frac (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082E0AtanDown ^ 2) = (q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanDown) := pow_two q11EdgeS005G008082E0AtanDown
  have hBridge8 : (q11EdgeS005G008082E0AtanDown ^ 2) = N3.frac (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082E0AtanDown ^ 2)) = N3.frac (-17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082E0AtanH4 = N3.frac (13138609007827859863585607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bd1b76b00b3b8760
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17730556437006784242481 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-17730556437006784242481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G008082E0AtanDown ^ 2)) * q11EdgeS005G008082E0AtanH5) = N3.frac (-17730556437006784242481) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-17730556437006784242481 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13138609007827859863585607 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G008082E0AtanDown ^ 2)) * q11EdgeS005G008082E0AtanH5)) = N3.frac (13138609007827859863585607) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13138609007827859863585607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13138609007827859863585607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G008082E0AtanDown ^ 2)) * q11EdgeS005G008082E0AtanH5)) = q11EdgeS005G008082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082E0AtanDown ^ 2) 4 1 q11EdgeS005G008082E0AtanH5 q11EdgeS005G008082E0AtanH4 q11EdgeS005G008082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e6e0604d8a07bb66 : q11EdgeS005G008082E0AtanH3 = N3.frac (143057978156139985844953571271052250166557394757855) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G008082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082E0AtanH3_exact : hsum (-q11EdgeS005G008082E0AtanDown ^ 2) 3 3 = q11EdgeS005G008082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G008082E0AtanDown = N3.frac (133156135559) (1099511627776) := by simp only [q11EdgeS005G008082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (133156135559 : Int) * (133156135559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17730556437006784242481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanDown) = N3.frac (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082E0AtanDown ^ 2) = (q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanDown) := pow_two q11EdgeS005G008082E0AtanDown
  have hBridge8 : (q11EdgeS005G008082E0AtanDown ^ 2) = N3.frac (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082E0AtanDown ^ 2)) = N3.frac (-17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082E0AtanH3 = N3.frac (143057978156139985844953571271052250166557394757855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e6e0604d8a07bb66
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082E0AtanH4 = N3.frac (13138609007827859863585607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bd1b76b00b3b8760
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-17730556437006784242481 : Int) * (13138609007827859863585607 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-232954848517057579601603881122824111339989570967 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082E0AtanDown ^ 2)) * q11EdgeS005G008082E0AtanH4) = N3.frac (-232954848517057579601603881122824111339989570967) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-232954848517057579601603881122824111339989570967 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143057978156139985844953571271052250166557394757855 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G008082E0AtanDown ^ 2)) * q11EdgeS005G008082E0AtanH4)) = N3.frac (143057978156139985844953571271052250166557394757855) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143057978156139985844953571271052250166557394757855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143057978156139985844953571271052250166557394757855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G008082E0AtanDown ^ 2)) * q11EdgeS005G008082E0AtanH4)) = q11EdgeS005G008082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082E0AtanDown ^ 2) 3 2 q11EdgeS005G008082E0AtanH4 q11EdgeS005G008082E0AtanH3 q11EdgeS005G008082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4261ec725c40dce5 : q11EdgeS005G008082E0AtanH2 = N3.frac (1211742528114112721615680251604797302375187949176829004855444717862788313493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G008082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082E0AtanH2_exact : hsum (-q11EdgeS005G008082E0AtanDown ^ 2) 2 4 = q11EdgeS005G008082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G008082E0AtanDown = N3.frac (133156135559) (1099511627776) := by simp only [q11EdgeS005G008082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (133156135559 : Int) * (133156135559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17730556437006784242481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanDown) = N3.frac (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082E0AtanDown ^ 2) = (q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanDown) := pow_two q11EdgeS005G008082E0AtanDown
  have hBridge8 : (q11EdgeS005G008082E0AtanDown ^ 2) = N3.frac (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082E0AtanDown ^ 2)) = N3.frac (-17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082E0AtanH2 = N3.frac (1211742528114112721615680251604797302375187949176829004855444717862788313493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4261ec725c40dce5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082E0AtanH3 = N3.frac (143057978156139985844953571271052250166557394757855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e6e0604d8a07bb66
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-17730556437006784242481 : Int) * (143057978156139985844953571271052250166557394757855 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2536497555461523757108983282009045818651678271594986624565675926599438255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082E0AtanDown ^ 2)) * q11EdgeS005G008082E0AtanH3) = N3.frac (-2536497555461523757108983282009045818651678271594986624565675926599438255) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2536497555461523757108983282009045818651678271594986624565675926599438255 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1211742528114112721615680251604797302375187949176829004855444717862788313493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G008082E0AtanDown ^ 2)) * q11EdgeS005G008082E0AtanH3)) = N3.frac (1211742528114112721615680251604797302375187949176829004855444717862788313493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1211742528114112721615680251604797302375187949176829004855444717862788313493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1211742528114112721615680251604797302375187949176829004855444717862788313493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G008082E0AtanDown ^ 2)) * q11EdgeS005G008082E0AtanH3)) = q11EdgeS005G008082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082E0AtanDown ^ 2) 2 3 q11EdgeS005G008082E0AtanH3 q11EdgeS005G008082E0AtanH2 q11EdgeS005G008082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_79be62d76ae603c3 : q11EdgeS005G008082E0AtanH1 = N3.frac (2445580157206802589624328316000265866351496449206289726973259882725548459798749078384074700855649147) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G008082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082E0AtanH1_exact : hsum (-q11EdgeS005G008082E0AtanDown ^ 2) 1 5 = q11EdgeS005G008082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G008082E0AtanDown = N3.frac (133156135559) (1099511627776) := by simp only [q11EdgeS005G008082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (133156135559 : Int) * (133156135559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17730556437006784242481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanDown) = N3.frac (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082E0AtanDown ^ 2) = (q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanDown) := pow_two q11EdgeS005G008082E0AtanDown
  have hBridge8 : (q11EdgeS005G008082E0AtanDown ^ 2) = N3.frac (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082E0AtanDown ^ 2)) = N3.frac (-17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082E0AtanH1 = N3.frac (2445580157206802589624328316000265866351496449206289726973259882725548459798749078384074700855649147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_79be62d76ae603c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082E0AtanH2 = N3.frac (1211742528114112721615680251604797302375187949176829004855444717862788313493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4261ec725c40dce5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17730556437006784242481 : Int) * (1211742528114112721615680251604797302375187949176829004855444717862788313493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-21484869281848555541921754625566826014627274115644222315573174309115323477890756892446509556096133 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082E0AtanDown ^ 2)) * q11EdgeS005G008082E0AtanH2) = N3.frac (-21484869281848555541921754625566826014627274115644222315573174309115323477890756892446509556096133) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-21484869281848555541921754625566826014627274115644222315573174309115323477890756892446509556096133 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2445580157206802589624328316000265866351496449206289726973259882725548459798749078384074700855649147 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G008082E0AtanDown ^ 2)) * q11EdgeS005G008082E0AtanH2)) = N3.frac (2445580157206802589624328316000265866351496449206289726973259882725548459798749078384074700855649147) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2445580157206802589624328316000265866351496449206289726973259882725548459798749078384074700855649147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2445580157206802589624328316000265866351496449206289726973259882725548459798749078384074700855649147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G008082E0AtanDown ^ 2)) * q11EdgeS005G008082E0AtanH2)) = q11EdgeS005G008082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082E0AtanDown ^ 2) 1 4 q11EdgeS005G008082E0AtanH2 q11EdgeS005G008082E0AtanH1 q11EdgeS005G008082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8aba3da969cd068d : q11EdgeS005G008082E0AtanH0 = N3.frac (8904134330572559126153314814106945550324088164885504452008073338903312546058867153451505585075924373695830659384578155734133) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G008082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082E0AtanH0_exact : hsum (-q11EdgeS005G008082E0AtanDown ^ 2) 0 6 = q11EdgeS005G008082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G008082E0AtanDown = N3.frac (133156135559) (1099511627776) := by simp only [q11EdgeS005G008082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (133156135559 : Int) * (133156135559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17730556437006784242481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanDown) = N3.frac (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082E0AtanDown ^ 2) = (q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanDown) := pow_two q11EdgeS005G008082E0AtanDown
  have hBridge8 : (q11EdgeS005G008082E0AtanDown ^ 2) = N3.frac (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082E0AtanDown ^ 2)) = N3.frac (-17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082E0AtanH0 = N3.frac (8904134330572559126153314814106945550324088164885504452008073338903312546058867153451505585075924373695830659384578155734133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8aba3da969cd068d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082E0AtanH1 = N3.frac (2445580157206802589624328316000265866351496449206289726973259882725548459798749078384074700855649147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_79be62d76ae603c3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17730556437006784242481 : Int) * (2445580157206802589624328316000265866351496449206289726973259882725548459798749078384074700855649147 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-43361496998579137004445116883490594228342407267755019950161331510031464229487585940215564039753212229573831500991908813707 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082E0AtanDown ^ 2)) * q11EdgeS005G008082E0AtanH1) = N3.frac (-43361496998579137004445116883490594228342407267755019950161331510031464229487585940215564039753212229573831500991908813707) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-43361496998579137004445116883490594228342407267755019950161331510031464229487585940215564039753212229573831500991908813707 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8904134330572559126153314814106945550324088164885504452008073338903312546058867153451505585075924373695830659384578155734133 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G008082E0AtanDown ^ 2)) * q11EdgeS005G008082E0AtanH1)) = N3.frac (8904134330572559126153314814106945550324088164885504452008073338903312546058867153451505585075924373695830659384578155734133) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8904134330572559126153314814106945550324088164885504452008073338903312546058867153451505585075924373695830659384578155734133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8904134330572559126153314814106945550324088164885504452008073338903312546058867153451505585075924373695830659384578155734133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G008082E0AtanDown ^ 2)) * q11EdgeS005G008082E0AtanH1)) = q11EdgeS005G008082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082E0AtanDown ^ 2) 0 5 q11EdgeS005G008082E0AtanH1 q11EdgeS005G008082E0AtanH0 q11EdgeS005G008082E0AtanH1_exact hBridge33
theorem q11EdgeS005G008082E0AtanP0_exact : (q11EdgeS005G008082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G008082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G008082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G008082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ced5be77b5f6c29a : q11EdgeS005G008082E0AtanP1 = N3.frac (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G008082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082E0AtanP1_exact : (q11EdgeS005G008082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G008082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G008082E0AtanP1 = N3.frac (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ced5be77b5f6c29a
  have hBridge2 : q11EdgeS005G008082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082E0AtanDown = N3.frac (133156135559) (1099511627776) := by simp only [q11EdgeS005G008082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (133156135559 : Int) * (133156135559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17730556437006784242481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanDown) = N3.frac (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082E0AtanDown ^ 2) = (q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanDown) := pow_two q11EdgeS005G008082E0AtanDown
  have hBridge10 : (q11EdgeS005G008082E0AtanDown ^ 2) = N3.frac (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17730556437006784242481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17730556437006784242481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082E0AtanP0 * (q11EdgeS005G008082E0AtanDown ^ 2)) = N3.frac (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17730556437006784242481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (17730556437006784242481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082E0AtanP0 * (q11EdgeS005G008082E0AtanDown ^ 2)) = q11EdgeS005G008082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082E0AtanDown ^ 2) 0 q11EdgeS005G008082E0AtanP0 q11EdgeS005G008082E0AtanP1 q11EdgeS005G008082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c2ab80f69a8b4a27 : q11EdgeS005G008082E0AtanP2 = N3.frac (314372631565882711757383372826340041005035361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G008082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082E0AtanP2_exact : (q11EdgeS005G008082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G008082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G008082E0AtanP2 = N3.frac (314372631565882711757383372826340041005035361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c2ab80f69a8b4a27
  have hBridge2 : q11EdgeS005G008082E0AtanP1 = N3.frac (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ced5be77b5f6c29a
  have hBridge3 : q11EdgeS005G008082E0AtanDown = N3.frac (133156135559) (1099511627776) := by simp only [q11EdgeS005G008082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (133156135559 : Int) * (133156135559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17730556437006784242481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanDown) = N3.frac (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082E0AtanDown ^ 2) = (q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanDown) := pow_two q11EdgeS005G008082E0AtanDown
  have hBridge10 : (q11EdgeS005G008082E0AtanDown ^ 2) = N3.frac (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17730556437006784242481 : Int) * (17730556437006784242481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (314372631565882711757383372826340041005035361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082E0AtanP1 * (q11EdgeS005G008082E0AtanDown ^ 2)) = N3.frac (314372631565882711757383372826340041005035361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (314372631565882711757383372826340041005035361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (314372631565882711757383372826340041005035361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082E0AtanP1 * (q11EdgeS005G008082E0AtanDown ^ 2)) = q11EdgeS005G008082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082E0AtanDown ^ 2) 1 q11EdgeS005G008082E0AtanP1 q11EdgeS005G008082E0AtanP2 q11EdgeS005G008082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1a261b1bac792ba2 : q11EdgeS005G008082E0AtanP3 = N3.frac (5574001686229223884698822366386202215636005186533106399831003370641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G008082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082E0AtanP3_exact : (q11EdgeS005G008082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G008082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G008082E0AtanP3 = N3.frac (5574001686229223884698822366386202215636005186533106399831003370641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1a261b1bac792ba2
  have hBridge2 : q11EdgeS005G008082E0AtanP2 = N3.frac (314372631565882711757383372826340041005035361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c2ab80f69a8b4a27
  have hBridge3 : q11EdgeS005G008082E0AtanDown = N3.frac (133156135559) (1099511627776) := by simp only [q11EdgeS005G008082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (133156135559 : Int) * (133156135559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17730556437006784242481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanDown) = N3.frac (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082E0AtanDown ^ 2) = (q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanDown) := pow_two q11EdgeS005G008082E0AtanDown
  have hBridge10 : (q11EdgeS005G008082E0AtanDown ^ 2) = N3.frac (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (314372631565882711757383372826340041005035361 : Int) * (17730556437006784242481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5574001686229223884698822366386202215636005186533106399831003370641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082E0AtanP2 * (q11EdgeS005G008082E0AtanDown ^ 2)) = N3.frac (5574001686229223884698822366386202215636005186533106399831003370641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5574001686229223884698822366386202215636005186533106399831003370641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5574001686229223884698822366386202215636005186533106399831003370641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082E0AtanP2 * (q11EdgeS005G008082E0AtanDown ^ 2)) = q11EdgeS005G008082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082E0AtanDown ^ 2) 2 q11EdgeS005G008082E0AtanP2 q11EdgeS005G008082E0AtanP3 q11EdgeS005G008082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5c8fcc394c5ddc22 : q11EdgeS005G008082E0AtanP4 = N3.frac (98830151477658235185389732648030683719017344028573529499949106755038105830404956860400321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G008082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082E0AtanP4_exact : (q11EdgeS005G008082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G008082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G008082E0AtanP4 = N3.frac (98830151477658235185389732648030683719017344028573529499949106755038105830404956860400321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5c8fcc394c5ddc22
  have hBridge2 : q11EdgeS005G008082E0AtanP3 = N3.frac (5574001686229223884698822366386202215636005186533106399831003370641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1a261b1bac792ba2
  have hBridge3 : q11EdgeS005G008082E0AtanDown = N3.frac (133156135559) (1099511627776) := by simp only [q11EdgeS005G008082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (133156135559 : Int) * (133156135559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17730556437006784242481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanDown) = N3.frac (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082E0AtanDown ^ 2) = (q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanDown) := pow_two q11EdgeS005G008082E0AtanDown
  have hBridge10 : (q11EdgeS005G008082E0AtanDown ^ 2) = N3.frac (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5574001686229223884698822366386202215636005186533106399831003370641 : Int) * (17730556437006784242481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (98830151477658235185389732648030683719017344028573529499949106755038105830404956860400321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082E0AtanP3 * (q11EdgeS005G008082E0AtanDown ^ 2)) = N3.frac (98830151477658235185389732648030683719017344028573529499949106755038105830404956860400321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (98830151477658235185389732648030683719017344028573529499949106755038105830404956860400321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (98830151477658235185389732648030683719017344028573529499949106755038105830404956860400321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082E0AtanP3 * (q11EdgeS005G008082E0AtanDown ^ 2)) = q11EdgeS005G008082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082E0AtanDown ^ 2) 3 q11EdgeS005G008082E0AtanP3 q11EdgeS005G008082E0AtanP4 q11EdgeS005G008082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8afe2e7a4b167a23 : q11EdgeS005G008082E0AtanP5 = N3.frac (1752313578452548771264430206477793704522506070865945937936066466164606730928959371756226628993181577244394236401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G008082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082E0AtanP5_exact : (q11EdgeS005G008082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G008082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G008082E0AtanP5 = N3.frac (1752313578452548771264430206477793704522506070865945937936066466164606730928959371756226628993181577244394236401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8afe2e7a4b167a23
  have hBridge2 : q11EdgeS005G008082E0AtanP4 = N3.frac (98830151477658235185389732648030683719017344028573529499949106755038105830404956860400321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5c8fcc394c5ddc22
  have hBridge3 : q11EdgeS005G008082E0AtanDown = N3.frac (133156135559) (1099511627776) := by simp only [q11EdgeS005G008082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (133156135559 : Int) * (133156135559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17730556437006784242481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanDown) = N3.frac (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082E0AtanDown ^ 2) = (q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanDown) := pow_two q11EdgeS005G008082E0AtanDown
  have hBridge10 : (q11EdgeS005G008082E0AtanDown ^ 2) = N3.frac (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (98830151477658235185389732648030683719017344028573529499949106755038105830404956860400321 : Int) * (17730556437006784242481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1752313578452548771264430206477793704522506070865945937936066466164606730928959371756226628993181577244394236401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082E0AtanP4 * (q11EdgeS005G008082E0AtanDown ^ 2)) = N3.frac (1752313578452548771264430206477793704522506070865945937936066466164606730928959371756226628993181577244394236401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1752313578452548771264430206477793704522506070865945937936066466164606730928959371756226628993181577244394236401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1752313578452548771264430206477793704522506070865945937936066466164606730928959371756226628993181577244394236401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082E0AtanP4 * (q11EdgeS005G008082E0AtanDown ^ 2)) = q11EdgeS005G008082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082E0AtanDown ^ 2) 4 q11EdgeS005G008082E0AtanP4 q11EdgeS005G008082E0AtanP5 q11EdgeS005G008082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7dc3af02dc6ce3a9 : q11EdgeS005G008082E0AtanP6 = N3.frac (31069494798086231235617954534218820764770642275597151861472874923003105826227781052726466834288858107793085919101138265534703220750881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G008082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082E0AtanP6_exact : (q11EdgeS005G008082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G008082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G008082E0AtanP6 = N3.frac (31069494798086231235617954534218820764770642275597151861472874923003105826227781052726466834288858107793085919101138265534703220750881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7dc3af02dc6ce3a9
  have hBridge2 : q11EdgeS005G008082E0AtanP5 = N3.frac (1752313578452548771264430206477793704522506070865945937936066466164606730928959371756226628993181577244394236401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8afe2e7a4b167a23
  have hBridge3 : q11EdgeS005G008082E0AtanDown = N3.frac (133156135559) (1099511627776) := by simp only [q11EdgeS005G008082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (133156135559 : Int) * (133156135559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17730556437006784242481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanDown) = N3.frac (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082E0AtanDown ^ 2) = (q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanDown) := pow_two q11EdgeS005G008082E0AtanDown
  have hBridge10 : (q11EdgeS005G008082E0AtanDown ^ 2) = N3.frac (17730556437006784242481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1752313578452548771264430206477793704522506070865945937936066466164606730928959371756226628993181577244394236401 : Int) * (17730556437006784242481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (31069494798086231235617954534218820764770642275597151861472874923003105826227781052726466834288858107793085919101138265534703220750881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082E0AtanP5 * (q11EdgeS005G008082E0AtanDown ^ 2)) = N3.frac (31069494798086231235617954534218820764770642275597151861472874923003105826227781052726466834288858107793085919101138265534703220750881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31069494798086231235617954534218820764770642275597151861472874923003105826227781052726466834288858107793085919101138265534703220750881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (31069494798086231235617954534218820764770642275597151861472874923003105826227781052726466834288858107793085919101138265534703220750881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082E0AtanP5 * (q11EdgeS005G008082E0AtanDown ^ 2)) = q11EdgeS005G008082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082E0AtanDown ^ 2) 5 q11EdgeS005G008082E0AtanP5 q11EdgeS005G008082E0AtanP6 q11EdgeS005G008082E0AtanP5_exact hBridge19
def q11EdgeS005G008082E0AtanSeries : QI := ⟨((18633562367788809929485923116212266401228978068555643608059984911200823782686988193650958317638268229533576747816983867057639712595561608089171868222693656575201 : Rat) / (45045 * 2 ^ 520)), ((18633562367958099153392216441968307303897043933011415072598471407086492805799269616626246859139064934756304179180261034983963157274902077835835696844893912482591 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G008082E0AtanShifted : QI := ⟨((11265451108143155218073975585735794829625749105648205471169970939395499528199722265313387581729732224805697082007953265194055036933310795050107251768504919592885657323633294609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((11265451108159299896577098462003831916110061709141236223664252455702676749421204373070459547695849169467472459364489632433129705898903665511743309488395883530421772831921357551 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G008082E0AtanPositive : QI := ⟨((11265451108143155218073975585735794829625749105648205471169970939395499528199722265313387581729732224805697082007953265194055036933310795050107251768504919592885657323633294609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((11265451108159299896577098462003831916110061709141236223664252455702676749421204373070459547695849169467472459364489632433129705898903665511743309488395883530421772831921357551 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G008082E0AtanValue : QI := ⟨((840047783775 : Rat) / 1099511627776), ((840047783777 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8e605587232bf69c : q11EdgeS005G008082E0AtanSeries.lo = N3.frac (18633562367788809929485923116212266401228978068555643608059984911200823782686988193650958317638268229533576747816983867057639712595561608089171868222693656575201) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cb8fecfccbd21216 : q11EdgeS005G008082E0AtanSeries.hi = N3.frac (18633562367958099153392216441968307303897043933011415072598471407086492805799269616626246859139064934756304179180261034983963157274902077835835696844893912482591) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082E0AtanSeries_exact : atser q11EdgeS005G008082E0AtanRatio = q11EdgeS005G008082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G008082E0AtanRatio q11EdgeS005G008082E0AtanDown q11EdgeS005G008082E0AtanUp q11EdgeS005G008082E0AtanH0 q11EdgeS005G008082E0AtanP6 q11EdgeS005G008082E0AtanSeries
    q11EdgeS005G008082E0AtanDown_exact q11EdgeS005G008082E0AtanUp_exact q11EdgeS005G008082E0AtanH0_exact q11EdgeS005G008082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082E0AtanDown = N3.frac (133156135559) (1099511627776) := by simp only [q11EdgeS005G008082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G008082E0AtanUp = N3.frac (16644516945) (137438953472) := by simp only [q11EdgeS005G008082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G008082E0AtanH0 = N3.frac (8904134330572559126153314814106945550324088164885504452008073338903312546058867153451505585075924373695830659384578155734133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8aba3da969cd068d
  have hBridge7 : q11EdgeS005G008082E0AtanP6 = N3.frac (31069494798086231235617954534218820764770642275597151861472874923003105826227781052726466834288858107793085919101138265534703220750881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7dc3af02dc6ce3a9
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (133156135559 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G008082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (133156135559 : Int) * (8904134330572559126153314814106945550324088164885504452008073338903312546058867153451505585075924373695830659384578155734133 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1185640117957265401087613369604427327222386140066561774525685023277423233777159945878961132419015393211074201114121244418964426911335347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanH0) = N3.frac (1185640117957265401087613369604427327222386140066561774525685023277423233777159945878961132419015393211074201114121244418964426911335347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (133156135559 : Int) * (31069494798086231235617954534218820764770642275597151861472874923003105826227781052726466834288858107793085919101138265534703220750881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4137093861083615540181364423092740001922923694392910590940591322648853246775209111468617144333684779564612382966765274316741079681138212204677479 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanP6) = N3.frac (4137093861083615540181364423092740001922923694392910590940591322648853246775209111468617144333684779564612382966765274316741079681138212204677479) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (4137093861083615540181364423092740001922923694392910590940591322648853246775209111468617144333684779564612382966765274316741079681138212204677479 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4137093861083615540181364423092740001922923694392910590940591322648853246775209111468617144333684779564612382966765274316741079681138212204677479 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanP6) / (13 : Rat)) = N3.frac (4137093861083615540181364423092740001922923694392910590940591322648853246775209111468617144333684779564612382966765274316741079681138212204677479) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1185640117957265401087613369604427327222386140066561774525685023277423233777159945878961132419015393211074201114121244418964426911335347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4137093861083615540181364423092740001922923694392910590940591322648853246775209111468617144333684779564612382966765274316741079681138212204677479 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18633562367788809929485923116212266401228978068555643608059984911200823782686988193650958317638268229533576747816983867057639712595561608089171868222693656575201 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanH0) - ((q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanP6) / (13 : Rat))) = N3.frac (18633562367788809929485923116212266401228978068555643608059984911200823782686988193650958317638268229533576747816983867057639712595561608089171868222693656575201) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1185640117957265401087613369604427327222386140066561774525685023277423233777159945878961132419015393211074201114121244418964426911335347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4137093861083615540181364423092740001922923694392910590940591322648853246775209111468617144333684779564612382966765274316741079681138212204677479 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18633562367817479989943232571905723256681010756768969469262127781596042080552944746651110516780745746343809183339366630871599395946576623771362156033272071504671 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanH0) + ((q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanP6) / (13 : Rat))) = N3.frac (18633562367817479989943232571905723256681010756768969469262127781596042080552944746651110516780745746343809183339366630871599395946576623771362156033272071504671) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((16644516945 : Int) * 1099511627776 - (133156135559 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G008082E0AtanUp - q11EdgeS005G008082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((18633562367817479989943232571905723256681010756768969469262127781596042080552944746651110516780745746343809183339366630871599395946576623771362156033272071504671 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18633562367958099153392216441968307303897043933011415072598471407086492805799269616626246859139064934756304179180261034983963157274902077835835696844893912482591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanH0) + ((q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G008082E0AtanUp - q11EdgeS005G008082E0AtanDown)) = N3.frac (18633562367958099153392216441968307303897043933011415072598471407086492805799269616626246859139064934756304179180261034983963157274902077835835696844893912482591) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G008082E0AtanSeries.lo = N3.frac (18633562367788809929485923116212266401228978068555643608059984911200823782686988193650958317638268229533576747816983867057639712595561608089171868222693656575201) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e605587232bf69c
  have hBridge52 : q11EdgeS005G008082E0AtanSeries.hi = N3.frac (18633562367958099153392216441968307303897043933011415072598471407086492805799269616626246859139064934756304179180261034983963157274902077835835696844893912482591) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb8fecfccbd21216
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (18633562367788809929485923116212266401228978068555643608059984911200823782686988193650958317638268229533576747816983867057639712595561608089171868222693656575201 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18633562367788809929485923116212266401228978068555643608059984911200823782686988193650958317638268229533576747816983867057639712595561608089171868222693656575201 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanH0) - ((q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanP6) / (13 : Rat))) = q11EdgeS005G008082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (18633562367958099153392216441968307303897043933011415072598471407086492805799269616626246859139064934756304179180261034983963157274902077835835696844893912482591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18633562367958099153392216441968307303897043933011415072598471407086492805799269616626246859139064934756304179180261034983963157274902077835835696844893912482591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanH0) + ((q11EdgeS005G008082E0AtanDown * q11EdgeS005G008082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G008082E0AtanUp - q11EdgeS005G008082E0AtanDown)) = q11EdgeS005G008082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bde0f1756267eb4e : q11EdgeS005G008082E0AtanShifted.lo = N3.frac (11265451108143155218073975585735794829625749105648205471169970939395499528199722265313387581729732224805697082007953265194055036933310795050107251768504919592885657323633294609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e32b1d7e026014d2 : q11EdgeS005G008082E0AtanShifted.hi = N3.frac (11265451108159299896577098462003831916110061709141236223664252455702676749421204373070459547695849169467472459364489632433129705898903665511743309488395883530421772831921357551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082E0AtanShifted_exact : atanS q11EdgeS005G008082E0AtanReduced = q11EdgeS005G008082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G008082E0AtanReduced q11EdgeS005G008082E0AtanRatio q11EdgeS005G008082E0AtanIndex q11EdgeS005G008082E0AtanSeries q11EdgeS005G008082E0AtanShifted
    q11EdgeS005G008082E0AtanIndex_exact q11EdgeS005G008082E0AtanRatio_exact q11EdgeS005G008082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G008082E0AtanSeries.lo = N3.frac (18633562367788809929485923116212266401228978068555643608059984911200823782686988193650958317638268229533576747816983867057639712595561608089171868222693656575201) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e605587232bf69c
  have hBridge9 : q11EdgeS005G008082E0AtanSeries.hi = N3.frac (18633562367958099153392216441968307303897043933011415072598471407086492805799269616626246859139064934756304179180261034983963157274902077835835696844893912482591) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb8fecfccbd21216
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (18633562367788809929485923116212266401228978068555643608059984911200823782686988193650958317638268229533576747816983867057639712595561608089171868222693656575201 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11265451108143155218073975585735794829625749105648205471169970939395499528199722265313387581729732224805697082007953265194055036933310795050107251768504919592885657323633294609 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G008082E0AtanSeries.lo) = N3.frac (11265451108143155218073975585735794829625749105648205471169970939395499528199722265313387581729732224805697082007953265194055036933310795050107251768504919592885657323633294609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (18633562367958099153392216441968307303897043933011415072598471407086492805799269616626246859139064934756304179180261034983963157274902077835835696844893912482591 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11265451108159299896577098462003831916110061709141236223664252455702676749421204373070459547695849169467472459364489632433129705898903665511743309488395883530421772831921357551 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G008082E0AtanSeries.hi) = N3.frac (11265451108159299896577098462003831916110061709141236223664252455702676749421204373070459547695849169467472459364489632433129705898903665511743309488395883530421772831921357551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G008082E0AtanShifted.lo = N3.frac (11265451108143155218073975585735794829625749105648205471169970939395499528199722265313387581729732224805697082007953265194055036933310795050107251768504919592885657323633294609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bde0f1756267eb4e
  have hBridge21 : q11EdgeS005G008082E0AtanShifted.hi = N3.frac (11265451108159299896577098462003831916110061709141236223664252455702676749421204373070459547695849169467472459364489632433129705898903665511743309488395883530421772831921357551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e32b1d7e026014d2
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (11265451108143155218073975585735794829625749105648205471169970939395499528199722265313387581729732224805697082007953265194055036933310795050107251768504919592885657323633294609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11265451108143155218073975585735794829625749105648205471169970939395499528199722265313387581729732224805697082007953265194055036933310795050107251768504919592885657323633294609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G008082E0AtanSeries.lo) = q11EdgeS005G008082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (11265451108159299896577098462003831916110061709141236223664252455702676749421204373070459547695849169467472459364489632433129705898903665511743309488395883530421772831921357551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11265451108159299896577098462003831916110061709141236223664252455702676749421204373070459547695849169467472459364489632433129705898903665511743309488395883530421772831921357551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G008082E0AtanSeries.hi) = q11EdgeS005G008082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G008082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_138b052480e435ca : q11EdgeS005G008082E0AtanPositive.lo = N3.frac (11265451108143155218073975585735794829625749105648205471169970939395499528199722265313387581729732224805697082007953265194055036933310795050107251768504919592885657323633294609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2e729a14eacb8bf9 : q11EdgeS005G008082E0AtanPositive.hi = N3.frac (11265451108159299896577098462003831916110061709141236223664252455702676749421204373070459547695849169467472459364489632433129705898903665511743309488395883530421772831921357551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082E0AtanPositive_exact : atanP q11EdgeS005G008082E0AtanMagnitude = q11EdgeS005G008082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G008082E0AtanMagnitude q11EdgeS005G008082E0AtanReduced q11EdgeS005G008082E0AtanShifted q11EdgeS005G008082E0AtanPositive
    q11EdgeS005G008082E0AtanReduced_exact q11EdgeS005G008082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082E0AtanMagnitude = N3.frac (2810802925942727440441) (2933632821575000000000) := by simp only [q11EdgeS005G008082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (2810802925942727440441 : Int) * 1 ≤ (1 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G008082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082E0AtanShifted.lo = N3.frac (11265451108143155218073975585735794829625749105648205471169970939395499528199722265313387581729732224805697082007953265194055036933310795050107251768504919592885657323633294609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bde0f1756267eb4e
  have hBridge10 : q11EdgeS005G008082E0AtanShifted.hi = N3.frac (11265451108159299896577098462003831916110061709141236223664252455702676749421204373070459547695849169467472459364489632433129705898903665511743309488395883530421772831921357551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e32b1d7e026014d2
  have hBridge11 : q11EdgeS005G008082E0AtanPositive.lo = N3.frac (11265451108143155218073975585735794829625749105648205471169970939395499528199722265313387581729732224805697082007953265194055036933310795050107251768504919592885657323633294609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_138b052480e435ca
  have hBridge12 : q11EdgeS005G008082E0AtanPositive.hi = N3.frac (11265451108159299896577098462003831916110061709141236223664252455702676749421204373070459547695849169467472459364489632433129705898903665511743309488395883530421772831921357551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e729a14eacb8bf9
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (11265451108143155218073975585735794829625749105648205471169970939395499528199722265313387581729732224805697082007953265194055036933310795050107251768504919592885657323633294609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11265451108143155218073975585735794829625749105648205471169970939395499528199722265313387581729732224805697082007953265194055036933310795050107251768504919592885657323633294609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G008082E0AtanShifted.lo = q11EdgeS005G008082E0AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (11265451108159299896577098462003831916110061709141236223664252455702676749421204373070459547695849169467472459364489632433129705898903665511743309488395883530421772831921357551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11265451108159299896577098462003831916110061709141236223664252455702676749421204373070459547695849169467472459364489632433129705898903665511743309488395883530421772831921357551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G008082E0AtanShifted.hi = q11EdgeS005G008082E0AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G008082E0AtanValue_exact : atanI q11EdgeS005G008082E0AtanArgument = q11EdgeS005G008082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G008082E0AtanArgument q11EdgeS005G008082E0AtanMagnitude q11EdgeS005G008082E0AtanPositive q11EdgeS005G008082E0AtanValue
    q11EdgeS005G008082E0AtanMagnitude_exact q11EdgeS005G008082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082E0AtanArgument = N3.frac (2810802925942727440441) (2933632821575000000000) := by simp only [q11EdgeS005G008082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 2933632821575000000000 ≤ (2810802925942727440441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G008082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082E0AtanPositive.lo = N3.frac (11265451108143155218073975585735794829625749105648205471169970939395499528199722265313387581729732224805697082007953265194055036933310795050107251768504919592885657323633294609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_138b052480e435ca
  have hBridge10 : q11EdgeS005G008082E0AtanPositive.hi = N3.frac (11265451108159299896577098462003831916110061709141236223664252455702676749421204373070459547695849169467472459364489632433129705898903665511743309488395883530421772831921357551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e729a14eacb8bf9
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (840047783775 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (11265451108143155218073975585735794829625749105648205471169970939395499528199722265313387581729732224805697082007953265194055036933310795050107251768504919592885657323633294609 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11511889938357506475173047787174889872793901074848710232281463813538682153658305376448696723166938660370356587291394734006634427152632582446088078994619512951779390051355459584 rfl
  have hInt13 : (11265451108143155218073975585735794829625749105648205471169970939395499528199722265313387581729732224805697082007953265194055036933310795050107251768504919592885657323633294609 : Int) * 1099511627776 < ((840047783775 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3233098054910664578301365202185030508365963021552275111946022154050352532246551156022993407715096615515812481361199605854384704958308170562630273531724679048220609948644540415 rfl
  have hBridge14 : (rdn q11EdgeS005G008082E0AtanPositive.lo) = N3.frac (840047783775) 1099511627776 := root129_rdn_cert (840047783775 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((840047783777 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (11265451108159299896577098462003831916110061709141236223664252455702676749421204373070459547695849169467472459364489632433129705898903665511743309488395883530421772831921357551 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14518163685978164206511131838518009246688743125061367014547892782889890786991082518958720879329262307846140575015508620512982433215462213130174538662324070257545094519718936575 rfl
  have hInt17 : (11265451108159299896577098462003831916110061709141236223664252455702676749421204373070459547695849169467472459364489632433129705898903665511743309488395883530421772831921357551 : Int) * 1099511627776 ≤ (840047783777 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 226824307290006846963281150841911134471120971339618329679593184699143898913774013512969251552772968040028493637085719348036698895478539878543813864020121742454905480281063424 rfl
  have hBridge18 : (rup q11EdgeS005G008082E0AtanPositive.hi) = N3.frac (840047783777) 1099511627776 := root129_rup_cert (840047783777 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G008082E0AtanValue.lo = N3.frac (840047783775) (1099511627776) := by simp only [q11EdgeS005G008082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G008082E0AtanValue.hi = N3.frac (840047783777) (1099511627776) := by simp only [q11EdgeS005G008082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (840047783775 : Int) * 1099511627776 = (840047783775 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G008082E0AtanPositive.lo) = q11EdgeS005G008082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (840047783777 : Int) * 1099511627776 = (840047783777 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G008082E0AtanPositive.hi) = q11EdgeS005G008082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G008082E0 : EV := ⟨⟨((311299889463 : Rat) / 1099511627776), ((311299889469 : Rat) / 1099511627776)⟩, ⟨((253299186373 : Rat) / 549755813888), ((126649593187 : Rat) / 274877906944)⟩, ⟨((840047783775 : Rat) / 1099511627776), ((840047783777 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G008082E0AtU_exact : edge q11EdgeS005G008082E0U q11EdgeS005G008082Y = q11EdgeS005G008082E0 := by
  refine q11Edge082_exact q11EdgeS005G008082E0U q11EdgeS005G008082Y q11EdgeS005G008082E0LogArgument q11EdgeS005G008082E0AtanArgument q11EdgeS005G008082E0LogValue q11EdgeS005G008082E0AtanValue q11EdgeS005G008082E0
    q11EdgeS005G008082E0LogArgument_exact q11EdgeS005G008082E0AtanArgument_exact q11EdgeS005G008082E0LogValue_exact q11EdgeS005G008082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082E0U = N3.frac (2810802925942727440441) (2562896631539764045000) := by simp only [q11EdgeS005G008082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 2562896631539764045000 ≤ (2810802925942727440441 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G008082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (512579326307952809 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 512579326307952809 ≤ (586726564315000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G008082E0LogValue.lo = N3.frac (253299186373) (274877906944) := by simp only [q11EdgeS005G008082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G008082E0LogValue.hi = N3.frac (126649593187) (137438953472) := by simp only [q11EdgeS005G008082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (253299186373 : Int) * (549755813888 : Int) = (253299186373 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082E0LogValue.lo) = N3.frac (253299186373) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (126649593187 : Int) * (274877906944 : Int) = (126649593187 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082E0LogValue.hi) = N3.frac (126649593187) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G008082E0AtanValue.lo = N3.frac (840047783775) (1099511627776) := by simp only [q11EdgeS005G008082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G008082E0AtanValue.hi = N3.frac (840047783777) (1099511627776) := by simp only [q11EdgeS005G008082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((253299186373 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-296456627515 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082E0LogValue.lo) - (1 : Rat)) = N3.frac (-296456627515) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (281793464716591326638890811392000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2810802925942727440441 : Int) * (-296456627515 : Int) * (281793464716591326638890811392000 : Int) = (-166656231206855055806797376866823 : Int) * 2562896631539764045000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082E0LogValue.lo) - (1 : Rat))) = N3.frac (-166656231206855055806797376866823) (281793464716591326638890811392000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (586726564315000000 : Int) * (840047783775 : Int) * (8806045772393478957465337856 : Int) = (7701224219292746109205078125 : Int) * 512579326307952809 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G008082Y * q11EdgeS005G008082E0AtanValue.lo) = N3.frac (7701224219292746109205078125) (8806045772393478957465337856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (281793464716591326638890811392000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (281793464716591326638890811392000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-166656231206855055806797376866823 : Int) * 8806045772393478957465337856 + (7701224219292746109205078125 : Int) * 281793464716591326638890811392000) * (281793464716591326638890811392000 : Int) = (79782943810512819687765123133177 : Int) * 281793464716591326638890811392000 * 8806045772393478957465337856 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082E0AtanValue.lo)) = N3.frac (79782943810512819687765123133177) (281793464716591326638890811392000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((126649593187 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-148228313757 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082E0LogValue.hi) - (1 : Rat)) = N3.frac (-148228313757) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (704483661791478316597227028480000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (2810802925942727440441 : Int) * (-148228313757 : Int) * (704483661791478316597227028480000 : Int) = (-416640578015732238054022078446837 : Int) * 2562896631539764045000 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeS005G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082E0LogValue.hi) - (1 : Rat))) = N3.frac (-416640578015732238054022078446837) (704483661791478316597227028480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (586726564315000000 : Int) * (840047783777 : Int) * (8806045772393478957465337856 : Int) = (7701224219311081314339921875 : Int) * 512579326307952809 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G008082Y * q11EdgeS005G008082E0AtanValue.hi) = N3.frac (7701224219311081314339921875) (8806045772393478957465337856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (704483661791478316597227028480000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (704483661791478316597227028480000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-416640578015732238054022078446837 : Int) * 8806045772393478957465337856 + (7701224219311081314339921875 : Int) * 704483661791478316597227028480000) * (704483661791478316597227028480000 : Int) = (199457359529154267093171671553163 : Int) * 704483661791478316597227028480000 * 8806045772393478957465337856 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082E0AtanValue.hi)) = N3.frac (199457359529154267093171671553163) (704483661791478316597227028480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (281793464716591326638890811392000 : Nat) := by decide +kernel
  have hInt79 : (311299889463 : Int) * 281793464716591326638890811392000 ≤ (79782943810512819687765123133177 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (79782943810512819687765123133177 : Int) * 1099511627776 < ((311299889463 : Int)+1) * 281793464716591326638890811392000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082E0AtanValue.lo))) = N3.frac (311299889463) 1099511627776 := root129_rdn_cert (311299889463 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (704483661791478316597227028480000 : Nat) := by decide +kernel
  have hInt83 : ((311299889469 : Int)-1) * 704483661791478316597227028480000 < (199457359529154267093171671553163 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (199457359529154267093171671553163 : Int) * 1099511627776 ≤ (311299889469 : Int) * 704483661791478316597227028480000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082E0AtanValue.hi))) = N3.frac (311299889469) 1099511627776 := root129_rup_cert (311299889469 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G008082E0.g.lo = N3.frac (311299889463) (1099511627776) := by simp only [q11EdgeS005G008082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (311299889463 : Int) * 1099511627776 = (311299889463 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082E0AtanValue.lo))) = q11EdgeS005G008082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G008082E0.g.hi = N3.frac (311299889469) (1099511627776) := by simp only [q11EdgeS005G008082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (311299889469 : Int) * 1099511627776 = (311299889469 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082E0AtanValue.hi))) = q11EdgeS005G008082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G008082E0.l.lo = N3.frac (253299186373) (549755813888) := by simp only [q11EdgeS005G008082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (253299186373 : Int) * 549755813888 = (253299186373 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082E0LogValue.lo) = q11EdgeS005G008082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G008082E0.l.hi = N3.frac (126649593187) (274877906944) := by simp only [q11EdgeS005G008082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (126649593187 : Int) * 274877906944 = (126649593187 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082E0LogValue.hi) = q11EdgeS005G008082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G008082E0.a.lo = N3.frac (840047783775) (1099511627776) := by simp only [q11EdgeS005G008082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (840047783775 : Int) * 1099511627776 = (840047783775 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G008082E0AtanValue.lo = q11EdgeS005G008082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G008082E0.a.hi = N3.frac (840047783777) (1099511627776) := by simp only [q11EdgeS005G008082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (840047783777 : Int) * 1099511627776 = (840047783777 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G008082E0AtanValue.hi = q11EdgeS005G008082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G008082E0_exact : edge (q11EdgeS005G008082X) q11EdgeS005G008082Y = q11EdgeS005G008082E0 := by
  rw [q11EdgeS005G008082E0U_exact]
  exact q11EdgeS005G008082E0AtU_exact

end Li2Lean.P0.Q11Data
end
