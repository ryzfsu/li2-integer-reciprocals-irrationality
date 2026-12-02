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

def q11EdgeS005G008082F04U : Rat := ((14343837767871665642941 : Rat) / 2562896631539764045000)
def q11EdgeS005G008082F04LogArgument : Rat := ((214351883442843703214067331498577746903129481 : Rat) / 6568439143957869066222210014274762025000000)
def q11EdgeS005G008082F04AtanArgument : Rat := ((14343837767871665642941 : Rat) / 2933632821575000000000)
theorem q11EdgeS005G008082F04U_exact : q11EdgeS005G008082X + frequencyEdge 4 = q11EdgeS005G008082F04U := by
  have hBridge1 : q11EdgeS005G008082X = N3.frac (2810802925942727440441) (2562896631539764045000) := by simp only [q11EdgeS005G008082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((2810802925942727440441 : Int) * 2 + (9 : Int) * 2562896631539764045000) * (2562896631539764045000 : Int) = (14343837767871665642941 : Int) * 2562896631539764045000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G008082X + frequencyEdge 4) = N3.frac (14343837767871665642941) (2562896631539764045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G008082F04U = N3.frac (14343837767871665642941) (2562896631539764045000) := by simp only [q11EdgeS005G008082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (14343837767871665642941 : Int) * 2562896631539764045000 = (14343837767871665642941 : Int) * 2562896631539764045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G008082X + frequencyEdge 4) = q11EdgeS005G008082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G008082F04LogArgument_exact : q11EdgeS005G008082F04U ^ 2 + q11EdgeS005G008082Y ^ 2 = q11EdgeS005G008082F04LogArgument := by
  have hBridge1 : q11EdgeS005G008082F04U = N3.frac (14343837767871665642941) (2562896631539764045000) := by simp only [q11EdgeS005G008082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (14343837767871665642941 : Int) * (14343837767871665642941 : Int) * (6568439143957869066222210014274762025000000 : Int) = (205745681911021607428586706498577746903129481 : Int) * 2562896631539764045000 * 2562896631539764045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082F04U * q11EdgeS005G008082F04U) = N3.frac (205745681911021607428586706498577746903129481) (6568439143957869066222210014274762025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F04U ^ 2) = (q11EdgeS005G008082F04U * q11EdgeS005G008082F04U) := pow_two q11EdgeS005G008082F04U
  have hBridge8 : (q11EdgeS005G008082F04U ^ 2) = N3.frac (205745681911021607428586706498577746903129481) (6568439143957869066222210014274762025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((205745681911021607428586706498577746903129481 : Int) * 262737565758314762648888400570990481 + (344248061272883831419225000000000000 : Int) * 6568439143957869066222210014274762025000000) * (6568439143957869066222210014274762025000000 : Int) = (214351883442843703214067331498577746903129481 : Int) * 6568439143957869066222210014274762025000000 * 262737565758314762648888400570990481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G008082F04U ^ 2) + (q11EdgeS005G008082Y ^ 2)) = N3.frac (214351883442843703214067331498577746903129481) (6568439143957869066222210014274762025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G008082F04LogArgument = N3.frac (214351883442843703214067331498577746903129481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (214351883442843703214067331498577746903129481 : Int) * 6568439143957869066222210014274762025000000 = (214351883442843703214067331498577746903129481 : Int) * 6568439143957869066222210014274762025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G008082F04U ^ 2) + (q11EdgeS005G008082Y ^ 2)) = q11EdgeS005G008082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G008082F04AtanArgument_exact : q11EdgeS005G008082F04U / q11EdgeS005G008082Y = q11EdgeS005G008082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G008082F04U = N3.frac (14343837767871665642941) (2562896631539764045000) := by simp only [q11EdgeS005G008082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082Y = N3.frac (586726564315000000) (512579326307952809) := by simp only [q11EdgeS005G008082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (586726564315000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (14343837767871665642941 : Int) * 512579326307952809 * (2933632821575000000000 : Int) = (14343837767871665642941 : Int) * 2562896631539764045000 * (586726564315000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082F04U / q11EdgeS005G008082Y) = N3.frac (14343837767871665642941) (2933632821575000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G008082F04AtanArgument = N3.frac (14343837767871665642941) (2933632821575000000000) := by simp only [q11EdgeS005G008082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (14343837767871665642941 : Int) * 2933632821575000000000 = (14343837767871665642941 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G008082F04U / q11EdgeS005G008082Y) = q11EdgeS005G008082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G008082F04LogK : Int := 5
def q11EdgeS005G008082F04LogDown : Rat := ((1121282312641 : Rat) / 1099511627776)
def q11EdgeS005G008082F04LogUp : Rat := ((560641156321 : Rat) / 549755813888)
def q11EdgeS005G008082F04LogY : Rat := ((21770684865 : Rat) / 2220793940417)
theorem q11EdgeS005G008082F04LogK_exact : logRed q11EdgeS005G008082F04LogArgument = q11EdgeS005G008082F04LogK := by
  have hBridge1 : q11EdgeS005G008082F04LogArgument = N3.frac (214351883442843703214067331498577746903129481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (6568439143957869066222210014274762025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (2270555409379678904866185408159025954908921 : Int) * 214351883442843703214067331498577746903129481 + (-74096420442529558194032630732794432913566049 : Int) * 6568439143957869066222210014274762025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G008082F04LogArgument.num = (214351883442843703214067331498577746903129481 : Int) ∧ q11EdgeS005G008082F04LogArgument.den = (6568439143957869066222210014274762025000000 : Nat) := N3.canonical hInt2 (2270555409379678904866185408159025954908921) (-74096420442529558194032630732794432913566049) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 214351883442843703214067331498577746903129481 := by decide +kernel
  have hInt6 : (214351883442843703214067331498577746903129481 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 214351883442843703214067331498577746903129481 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6568439143957869066222210014274762025000000 := by decide +kernel
  have hInt9 : (6568439143957869066222210014274762025000000 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 6568439143957869066222210014274762025000000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (210190052606651810119110720456792384800000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (214351883442843703214067331498577746903129481 : Int) * 1 * (210190052606651810119110720456792384800000000 : Int) = (214351883442843703214067331498577746903129481 : Int) * 6568439143957869066222210014274762025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082F04LogArgument / pow2z (5 : Int)) = N3.frac (214351883442843703214067331498577746903129481) (210190052606651810119110720456792384800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (210190052606651810119110720456792384800000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (214351883442843703214067331498577746903129481 : Int) * 3 ≤ (4 : Int) * 210190052606651810119110720456792384800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G008082F04LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (210190052606651810119110720456792384800000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 210190052606651810119110720456792384800000000 ≤ (214351883442843703214067331498577746903129481 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G008082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 142 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G008082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G008082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 214351883442843703214067331498577746903129481 : Int) - (Nat.log2 6568439143957869066222210014274762025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G008082F04LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS005G008082F04LogDown_exact : rdn (q11EdgeS005G008082F04LogArgument / pow2z q11EdgeS005G008082F04LogK) = q11EdgeS005G008082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G008082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G008082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G008082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F04LogArgument = N3.frac (214351883442843703214067331498577746903129481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (210190052606651810119110720456792384800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (214351883442843703214067331498577746903129481 : Int) * 1 * (210190052606651810119110720456792384800000000 : Int) = (214351883442843703214067331498577746903129481 : Int) * 6568439143957869066222210014274762025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082F04LogArgument / pow2z q11EdgeS005G008082F04LogK) = N3.frac (214351883442843703214067331498577746903129481) (210190052606651810119110720456792384800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (210190052606651810119110720456792384800000000 : Nat) := by decide +kernel
  have hInt17 : (1121282312641 : Int) * 210190052606651810119110720456792384800000000 ≤ (214351883442843703214067331498577746903129481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (214351883442843703214067331498577746903129481 : Int) * 1099511627776 < ((1121282312641 : Int)+1) * 210190052606651810119110720456792384800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G008082F04LogArgument / pow2z q11EdgeS005G008082F04LogK)) = N3.frac (1121282312641) 1099511627776 := root129_rdn_cert (1121282312641 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G008082F04LogDown = N3.frac (1121282312641) (1099511627776) := by simp only [q11EdgeS005G008082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1121282312641 : Int) * 1099511627776 = (1121282312641 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G008082F04LogArgument / pow2z q11EdgeS005G008082F04LogK)) = q11EdgeS005G008082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G008082F04LogUp_exact : rup (q11EdgeS005G008082F04LogArgument / pow2z q11EdgeS005G008082F04LogK) = q11EdgeS005G008082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G008082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G008082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G008082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F04LogArgument = N3.frac (214351883442843703214067331498577746903129481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (210190052606651810119110720456792384800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (214351883442843703214067331498577746903129481 : Int) * 1 * (210190052606651810119110720456792384800000000 : Int) = (214351883442843703214067331498577746903129481 : Int) * 6568439143957869066222210014274762025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082F04LogArgument / pow2z q11EdgeS005G008082F04LogK) = N3.frac (214351883442843703214067331498577746903129481) (210190052606651810119110720456792384800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (210190052606651810119110720456792384800000000 : Nat) := by decide +kernel
  have hInt17 : ((1121282312642 : Int)-1) * 210190052606651810119110720456792384800000000 < (214351883442843703214067331498577746903129481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (214351883442843703214067331498577746903129481 : Int) * 1099511627776 ≤ (1121282312642 : Int) * 210190052606651810119110720456792384800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G008082F04LogArgument / pow2z q11EdgeS005G008082F04LogK)) = N3.frac (1121282312642) 1099511627776 := root129_rup_cert (1121282312642 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G008082F04LogUp = N3.frac (560641156321) (549755813888) := by simp only [q11EdgeS005G008082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1121282312642 : Int) * 549755813888 = (560641156321 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G008082F04LogArgument / pow2z q11EdgeS005G008082F04LogK)) = q11EdgeS005G008082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G008082F04LogY_exact : logCoordinate q11EdgeS005G008082F04LogDown = q11EdgeS005G008082F04LogY := by
  have hBridge1 : q11EdgeS005G008082F04LogDown = N3.frac (1121282312641) (1099511627776) := by simp only [q11EdgeS005G008082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1121282312641 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (21770684865 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G008082F04LogDown - (1 : Rat)) = N3.frac (21770684865) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1121282312641 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2220793940417 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G008082F04LogDown + (1 : Rat)) = N3.frac (2220793940417) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2220793940417 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2220793940417 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21770684865 : Int) * 1099511627776 * (2220793940417 : Int) = (21770684865 : Int) * 1099511627776 * (2220793940417 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G008082F04LogDown - (1 : Rat)) / (q11EdgeS005G008082F04LogDown + (1 : Rat))) = N3.frac (21770684865) (2220793940417) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G008082F04LogDown = ((q11EdgeS005G008082F04LogDown - (1 : Rat)) / (q11EdgeS005G008082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G008082F04LogDown = N3.frac (21770684865) (2220793940417) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G008082F04LogY = N3.frac (21770684865) (2220793940417) := by simp only [q11EdgeS005G008082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2220793940417 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2220793940417 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (21770684865 : Int) * 2220793940417 = (21770684865 : Int) * 2220793940417 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G008082F04LogDown = q11EdgeS005G008082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G008082F04LogH0 : Rat := ((224691826987785480386413109604733000420783018348527571599674559107591756554112098879253021815229026763507763227053834770440348 : Rat) / 224684629104404299013140947302239789395313711386580202792193288262276866423977583796797934367508161057235075407477696640410573)
def q11EdgeS005G008082F04LogH1 : Rat := ((45559807249666556528400338799165583443253026440493520381485573007351107819646054997401702212407859437 : Rat) / 136671540649540238967620904281686451596411950490857775237387389690275326031071024666158001157779530471)
def q11EdgeS005G008082F04LogH2 : Rat := ((9237833290502950401328323628819236954114321053312914403736685999479715976288 : Rat) / 46185995845658801134708872252645575194832375576907529733391196859875644632065)
def q11EdgeS005G008082F04LogH3 : Rat := ((267582805614325627802339567868366493592718731954231 : Rat) / 1872939635084786388527078132859975386020774198352717)
def q11EdgeS005G008082F04LogH4 : Rat := ((54255448648196943468086804 : Rat) / 488260646853493708867255011)
def q11EdgeS005G008082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G008082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G008082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G008082F04LogP1 : Rat := ((473962719491140068225 : Rat) / 4931925725792865746133889)
def q11EdgeS005G008082F04LogP2 : Rat := ((224640659467437125532751574166057654650625 : Rat) / 24323891364737485565286728998181498519750314264321)
def q11EdgeS005G008082F04LogP3 : Rat := ((106471297869469620795993321643328341116866924033766451038890625 : Rat) / 119963625573139743207036031825053442064499676823136440865951160675001674369)
def q11EdgeS005G008082F04LogP4 : Rat := ((50463425885965049059983545734222487564058394648424488713562922335566238690812890625 : Rat) / 591651691123550818041648936284356933317800651475574784577434587403789290177796643576441563453591041)
def q11EdgeS005G008082F04LogP5 : Rat := ((23917782567751589023938300696738732326088243661883173742376273123290841053221056775487087157271962890625 : Rat) / 2917982196161094792378453861068049212926152095929613023275237509899699563947760828529843303474131961782273706590619436888449)
def q11EdgeS005G008082F04LogP6 : Rat := ((11336137270009326212472584204535102168272804629555658626753789714411760608775773288759853059169926648136797768356230712890625 : Rat) / 14391271460652467781859501010124758644335550052153872724304333401721626958892350141281925087882347338001866762165172030658379019182896480953511548161)
theorem q11EdgeS005G008082F04LogH6_exact : hsum (q11EdgeS005G008082F04LogY ^ 2) 6 0 = q11EdgeS005G008082F04LogH6 := by
  have hBridge1 : q11EdgeS005G008082F04LogY = N3.frac (21770684865) (2220793940417) := by simp only [q11EdgeS005G008082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2220793940417 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2220793940417 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4931925725792865746133889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21770684865 : Int) * (21770684865 : Int) * (4931925725792865746133889 : Int) = (473962719491140068225 : Int) * 2220793940417 * 2220793940417 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogY) = N3.frac (473962719491140068225) (4931925725792865746133889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F04LogY ^ 2) = (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogY) := pow_two q11EdgeS005G008082F04LogY
  have hBridge8 : (q11EdgeS005G008082F04LogY ^ 2) = N3.frac (473962719491140068225) (4931925725792865746133889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G008082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G008082F04LogH5_exact : hsum (q11EdgeS005G008082F04LogY ^ 2) 5 1 = q11EdgeS005G008082F04LogH5 := by
  have hBridge1 : q11EdgeS005G008082F04LogY = N3.frac (21770684865) (2220793940417) := by simp only [q11EdgeS005G008082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2220793940417 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2220793940417 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4931925725792865746133889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21770684865 : Int) * (21770684865 : Int) * (4931925725792865746133889 : Int) = (473962719491140068225 : Int) * 2220793940417 * 2220793940417 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogY) = N3.frac (473962719491140068225) (4931925725792865746133889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F04LogY ^ 2) = (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogY) := pow_two q11EdgeS005G008082F04LogY
  have hBridge8 : (q11EdgeS005G008082F04LogY ^ 2) = N3.frac (473962719491140068225) (4931925725792865746133889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4931925725792865746133889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (473962719491140068225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4931925725792865746133889 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082F04LogY ^ 2) * q11EdgeS005G008082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G008082F04LogY ^ 2) * q11EdgeS005G008082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G008082F04LogY ^ 2) * q11EdgeS005G008082F04LogH6)) = q11EdgeS005G008082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082F04LogY ^ 2) 5 0 q11EdgeS005G008082F04LogH6 q11EdgeS005G008082F04LogH5 q11EdgeS005G008082F04LogH6_exact hBridge32
theorem q11EdgeS005G008082F04LogH4_exact : hsum (q11EdgeS005G008082F04LogY ^ 2) 4 2 = q11EdgeS005G008082F04LogH4 := by
  have hBridge1 : q11EdgeS005G008082F04LogY = N3.frac (21770684865) (2220793940417) := by simp only [q11EdgeS005G008082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2220793940417 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2220793940417 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4931925725792865746133889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21770684865 : Int) * (21770684865 : Int) * (4931925725792865746133889 : Int) = (473962719491140068225 : Int) * 2220793940417 * 2220793940417 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogY) = N3.frac (473962719491140068225) (4931925725792865746133889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F04LogY ^ 2) = (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogY) := pow_two q11EdgeS005G008082F04LogY
  have hBridge8 : (q11EdgeS005G008082F04LogY ^ 2) = N3.frac (473962719491140068225) (4931925725792865746133889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F04LogH4 = N3.frac (54255448648196943468086804) (488260646853493708867255011) := by simp only [q11EdgeS005G008082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4931925725792865746133889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (54251182983721523207472779 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (473962719491140068225 : Int) * (1 : Int) * (54251182983721523207472779 : Int) = (473962719491140068225 : Int) * 4931925725792865746133889 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082F04LogY ^ 2) * q11EdgeS005G008082F04LogH5) = N3.frac (473962719491140068225) (54251182983721523207472779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (54251182983721523207472779 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (488260646853493708867255011 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 54251182983721523207472779 + (473962719491140068225 : Int) * 9) * (488260646853493708867255011 : Int) = (54255448648196943468086804 : Int) * 9 * 54251182983721523207472779 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G008082F04LogY ^ 2) * q11EdgeS005G008082F04LogH5)) = N3.frac (54255448648196943468086804) (488260646853493708867255011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (488260646853493708867255011 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (488260646853493708867255011 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (54255448648196943468086804 : Int) * 488260646853493708867255011 = (54255448648196943468086804 : Int) * 488260646853493708867255011 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G008082F04LogY ^ 2) * q11EdgeS005G008082F04LogH5)) = q11EdgeS005G008082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082F04LogY ^ 2) 4 1 q11EdgeS005G008082F04LogH5 q11EdgeS005G008082F04LogH4 q11EdgeS005G008082F04LogH5_exact hBridge32
theorem q11EdgeS005G008082F04LogH3_exact : hsum (q11EdgeS005G008082F04LogY ^ 2) 3 3 = q11EdgeS005G008082F04LogH3 := by
  have hBridge1 : q11EdgeS005G008082F04LogY = N3.frac (21770684865) (2220793940417) := by simp only [q11EdgeS005G008082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2220793940417 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2220793940417 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4931925725792865746133889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21770684865 : Int) * (21770684865 : Int) * (4931925725792865746133889 : Int) = (473962719491140068225 : Int) * 2220793940417 * 2220793940417 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogY) = N3.frac (473962719491140068225) (4931925725792865746133889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F04LogY ^ 2) = (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogY) := pow_two q11EdgeS005G008082F04LogY
  have hBridge8 : (q11EdgeS005G008082F04LogY ^ 2) = N3.frac (473962719491140068225) (4931925725792865746133889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F04LogH3 = N3.frac (267582805614325627802339567868366493592718731954231) (1872939635084786388527078132859975386020774198352717) := by simp only [q11EdgeS005G008082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082F04LogH4 = N3.frac (54255448648196943468086804) (488260646853493708867255011) := by simp only [q11EdgeS005G008082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4931925725792865746133889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (488260646853493708867255011 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (267562805012112341218154018979996483717253456907531 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (473962719491140068225 : Int) * (54255448648196943468086804 : Int) * (267562805012112341218154018979996483717253456907531 : Int) = (2857228887612369169364126910001410780753578100 : Int) * 4931925725792865746133889 * 488260646853493708867255011 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082F04LogY ^ 2) * q11EdgeS005G008082F04LogH4) = N3.frac (2857228887612369169364126910001410780753578100) (267562805012112341218154018979996483717253456907531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (267562805012112341218154018979996483717253456907531 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1872939635084786388527078132859975386020774198352717 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 267562805012112341218154018979996483717253456907531 + (2857228887612369169364126910001410780753578100 : Int) * 7) * (1872939635084786388527078132859975386020774198352717 : Int) = (267582805614325627802339567868366493592718731954231 : Int) * 7 * 267562805012112341218154018979996483717253456907531 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G008082F04LogY ^ 2) * q11EdgeS005G008082F04LogH4)) = N3.frac (267582805614325627802339567868366493592718731954231) (1872939635084786388527078132859975386020774198352717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1872939635084786388527078132859975386020774198352717 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1872939635084786388527078132859975386020774198352717 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (267582805614325627802339567868366493592718731954231 : Int) * 1872939635084786388527078132859975386020774198352717 = (267582805614325627802339567868366493592718731954231 : Int) * 1872939635084786388527078132859975386020774198352717 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G008082F04LogY ^ 2) * q11EdgeS005G008082F04LogH4)) = q11EdgeS005G008082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082F04LogY ^ 2) 3 2 q11EdgeS005G008082F04LogH4 q11EdgeS005G008082F04LogH3 q11EdgeS005G008082F04LogH4_exact hBridge32
theorem q11EdgeS005G008082F04LogH2_exact : hsum (q11EdgeS005G008082F04LogY ^ 2) 2 4 = q11EdgeS005G008082F04LogH2 := by
  have hBridge1 : q11EdgeS005G008082F04LogY = N3.frac (21770684865) (2220793940417) := by simp only [q11EdgeS005G008082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2220793940417 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2220793940417 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4931925725792865746133889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21770684865 : Int) * (21770684865 : Int) * (4931925725792865746133889 : Int) = (473962719491140068225 : Int) * 2220793940417 * 2220793940417 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogY) = N3.frac (473962719491140068225) (4931925725792865746133889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F04LogY ^ 2) = (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogY) := pow_two q11EdgeS005G008082F04LogY
  have hBridge8 : (q11EdgeS005G008082F04LogY ^ 2) = N3.frac (473962719491140068225) (4931925725792865746133889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F04LogH2 = N3.frac (9237833290502950401328323628819236954114321053312914403736685999479715976288) (46185995845658801134708872252645575194832375576907529733391196859875644632065) := by simp only [q11EdgeS005G008082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082F04LogH3 = N3.frac (267582805614325627802339567868366493592718731954231) (1872939635084786388527078132859975386020774198352717) := by simp only [q11EdgeS005G008082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4931925725792865746133889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1872939635084786388527078132859975386020774198352717 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9237199169131760226941774450529115038966475115381505946678239371975128926413 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (473962719491140068225 : Int) * (267582805614325627802339567868366493592718731954231 : Int) * (9237199169131760226941774450529115038966475115381505946678239371975128926413 : Int) = (126824274238034877309835658024383029569187586281691411689325500917409975 : Int) * 4931925725792865746133889 * 1872939635084786388527078132859975386020774198352717 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082F04LogY ^ 2) * q11EdgeS005G008082F04LogH3) = N3.frac (126824274238034877309835658024383029569187586281691411689325500917409975) (9237199169131760226941774450529115038966475115381505946678239371975128926413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9237199169131760226941774450529115038966475115381505946678239371975128926413 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (46185995845658801134708872252645575194832375576907529733391196859875644632065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9237199169131760226941774450529115038966475115381505946678239371975128926413 + (126824274238034877309835658024383029569187586281691411689325500917409975 : Int) * 5) * (46185995845658801134708872252645575194832375576907529733391196859875644632065 : Int) = (9237833290502950401328323628819236954114321053312914403736685999479715976288 : Int) * 5 * 9237199169131760226941774450529115038966475115381505946678239371975128926413 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G008082F04LogY ^ 2) * q11EdgeS005G008082F04LogH3)) = N3.frac (9237833290502950401328323628819236954114321053312914403736685999479715976288) (46185995845658801134708872252645575194832375576907529733391196859875644632065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46185995845658801134708872252645575194832375576907529733391196859875644632065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (46185995845658801134708872252645575194832375576907529733391196859875644632065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9237833290502950401328323628819236954114321053312914403736685999479715976288 : Int) * 46185995845658801134708872252645575194832375576907529733391196859875644632065 = (9237833290502950401328323628819236954114321053312914403736685999479715976288 : Int) * 46185995845658801134708872252645575194832375576907529733391196859875644632065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G008082F04LogY ^ 2) * q11EdgeS005G008082F04LogH3)) = q11EdgeS005G008082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082F04LogY ^ 2) 2 3 q11EdgeS005G008082F04LogH3 q11EdgeS005G008082F04LogH2 q11EdgeS005G008082F04LogH3_exact hBridge32
theorem q11EdgeS005G008082F04LogH1_exact : hsum (q11EdgeS005G008082F04LogY ^ 2) 1 5 = q11EdgeS005G008082F04LogH1 := by
  have hBridge1 : q11EdgeS005G008082F04LogY = N3.frac (21770684865) (2220793940417) := by simp only [q11EdgeS005G008082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2220793940417 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2220793940417 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4931925725792865746133889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21770684865 : Int) * (21770684865 : Int) * (4931925725792865746133889 : Int) = (473962719491140068225 : Int) * 2220793940417 * 2220793940417 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogY) = N3.frac (473962719491140068225) (4931925725792865746133889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F04LogY ^ 2) = (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogY) := pow_two q11EdgeS005G008082F04LogY
  have hBridge8 : (q11EdgeS005G008082F04LogY ^ 2) = N3.frac (473962719491140068225) (4931925725792865746133889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F04LogH1 = N3.frac (45559807249666556528400338799165583443253026440493520381485573007351107819646054997401702212407859437) (136671540649540238967620904281686451596411950490857775237387389690275326031071024666158001157779530471) := by simp only [q11EdgeS005G008082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082F04LogH2 = N3.frac (9237833290502950401328323628819236954114321053312914403736685999479715976288) (46185995845658801134708872252645575194832375576907529733391196859875644632065) := by simp only [q11EdgeS005G008082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4931925725792865746133889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (46185995845658801134708872252645575194832375576907529733391196859875644632065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (45557180216513412989206968093895483865470650163619258412462463230091775343690341555386000385926510157 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (473962719491140068225 : Int) * (9237833290502950401328323628819236954114321053312914403736685999479715976288 : Int) * (45557180216513412989206968093895483865470650163619258412462463230091775343690341555386000385926510157 : Int) = (875677717714513064456901756699859260792092291420656341036592419777491985237814005233942160449760 : Int) * 4931925725792865746133889 * 46185995845658801134708872252645575194832375576907529733391196859875644632065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082F04LogY ^ 2) * q11EdgeS005G008082F04LogH2) = N3.frac (875677717714513064456901756699859260792092291420656341036592419777491985237814005233942160449760) (45557180216513412989206968093895483865470650163619258412462463230091775343690341555386000385926510157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (45557180216513412989206968093895483865470650163619258412462463230091775343690341555386000385926510157 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (136671540649540238967620904281686451596411950490857775237387389690275326031071024666158001157779530471 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 45557180216513412989206968093895483865470650163619258412462463230091775343690341555386000385926510157 + (875677717714513064456901756699859260792092291420656341036592419777491985237814005233942160449760 : Int) * 3) * (136671540649540238967620904281686451596411950490857775237387389690275326031071024666158001157779530471 : Int) = (45559807249666556528400338799165583443253026440493520381485573007351107819646054997401702212407859437 : Int) * 3 * 45557180216513412989206968093895483865470650163619258412462463230091775343690341555386000385926510157 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G008082F04LogY ^ 2) * q11EdgeS005G008082F04LogH2)) = N3.frac (45559807249666556528400338799165583443253026440493520381485573007351107819646054997401702212407859437) (136671540649540238967620904281686451596411950490857775237387389690275326031071024666158001157779530471) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (136671540649540238967620904281686451596411950490857775237387389690275326031071024666158001157779530471 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (136671540649540238967620904281686451596411950490857775237387389690275326031071024666158001157779530471 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (45559807249666556528400338799165583443253026440493520381485573007351107819646054997401702212407859437 : Int) * 136671540649540238967620904281686451596411950490857775237387389690275326031071024666158001157779530471 = (45559807249666556528400338799165583443253026440493520381485573007351107819646054997401702212407859437 : Int) * 136671540649540238967620904281686451596411950490857775237387389690275326031071024666158001157779530471 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G008082F04LogY ^ 2) * q11EdgeS005G008082F04LogH2)) = q11EdgeS005G008082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082F04LogY ^ 2) 1 4 q11EdgeS005G008082F04LogH2 q11EdgeS005G008082F04LogH1 q11EdgeS005G008082F04LogH2_exact hBridge32
theorem q11EdgeS005G008082F04LogH0_exact : hsum (q11EdgeS005G008082F04LogY ^ 2) 0 6 = q11EdgeS005G008082F04LogH0 := by
  have hBridge1 : q11EdgeS005G008082F04LogY = N3.frac (21770684865) (2220793940417) := by simp only [q11EdgeS005G008082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2220793940417 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2220793940417 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4931925725792865746133889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21770684865 : Int) * (21770684865 : Int) * (4931925725792865746133889 : Int) = (473962719491140068225 : Int) * 2220793940417 * 2220793940417 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogY) = N3.frac (473962719491140068225) (4931925725792865746133889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F04LogY ^ 2) = (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogY) := pow_two q11EdgeS005G008082F04LogY
  have hBridge8 : (q11EdgeS005G008082F04LogY ^ 2) = N3.frac (473962719491140068225) (4931925725792865746133889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F04LogH0 = N3.frac (224691826987785480386413109604733000420783018348527571599674559107591756554112098879253021815229026763507763227053834770440348) (224684629104404299013140947302239789395313711386580202792193288262276866423977583796797934367508161057235075407477696640410573) := by simp only [q11EdgeS005G008082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082F04LogH1 = N3.frac (45559807249666556528400338799165583443253026440493520381485573007351107819646054997401702212407859437) (136671540649540238967620904281686451596411950490857775237387389690275326031071024666158001157779530471) := by simp only [q11EdgeS005G008082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4931925725792865746133889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (136671540649540238967620904281686451596411950490857775237387389690275326031071024666158001157779530471 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (224684629104404299013140947302239789395313711386580202792193288262276866423977583796797934367508161057235075407477696640410573 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (473962719491140068225 : Int) * (45559807249666556528400338799165583443253026440493520381485573007351107819646054997401702212407859437 : Int) * (224684629104404299013140947302239789395313711386580202792193288262276866423977583796797934367508161057235075407477696640410573 : Int) = (7197883381181373272162302493211025469306961947368807481270845314890130134515082455087447720865706272687819576138130029775 : Int) * 4931925725792865746133889 * 136671540649540238967620904281686451596411950490857775237387389690275326031071024666158001157779530471 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082F04LogY ^ 2) * q11EdgeS005G008082F04LogH1) = N3.frac (7197883381181373272162302493211025469306961947368807481270845314890130134515082455087447720865706272687819576138130029775) (224684629104404299013140947302239789395313711386580202792193288262276866423977583796797934367508161057235075407477696640410573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (224684629104404299013140947302239789395313711386580202792193288262276866423977583796797934367508161057235075407477696640410573 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (224684629104404299013140947302239789395313711386580202792193288262276866423977583796797934367508161057235075407477696640410573 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 224684629104404299013140947302239789395313711386580202792193288262276866423977583796797934367508161057235075407477696640410573 + (7197883381181373272162302493211025469306961947368807481270845314890130134515082455087447720865706272687819576138130029775 : Int) * 1) * (224684629104404299013140947302239789395313711386580202792193288262276866423977583796797934367508161057235075407477696640410573 : Int) = (224691826987785480386413109604733000420783018348527571599674559107591756554112098879253021815229026763507763227053834770440348 : Int) * 1 * 224684629104404299013140947302239789395313711386580202792193288262276866423977583796797934367508161057235075407477696640410573 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G008082F04LogY ^ 2) * q11EdgeS005G008082F04LogH1)) = N3.frac (224691826987785480386413109604733000420783018348527571599674559107591756554112098879253021815229026763507763227053834770440348) (224684629104404299013140947302239789395313711386580202792193288262276866423977583796797934367508161057235075407477696640410573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (224684629104404299013140947302239789395313711386580202792193288262276866423977583796797934367508161057235075407477696640410573 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (224684629104404299013140947302239789395313711386580202792193288262276866423977583796797934367508161057235075407477696640410573 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (224691826987785480386413109604733000420783018348527571599674559107591756554112098879253021815229026763507763227053834770440348 : Int) * 224684629104404299013140947302239789395313711386580202792193288262276866423977583796797934367508161057235075407477696640410573 = (224691826987785480386413109604733000420783018348527571599674559107591756554112098879253021815229026763507763227053834770440348 : Int) * 224684629104404299013140947302239789395313711386580202792193288262276866423977583796797934367508161057235075407477696640410573 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G008082F04LogY ^ 2) * q11EdgeS005G008082F04LogH1)) = q11EdgeS005G008082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082F04LogY ^ 2) 0 5 q11EdgeS005G008082F04LogH1 q11EdgeS005G008082F04LogH0 q11EdgeS005G008082F04LogH1_exact hBridge32
theorem q11EdgeS005G008082F04LogP0_exact : (q11EdgeS005G008082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G008082F04LogP0 := by
  have hBridge1 : q11EdgeS005G008082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G008082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G008082F04LogP1_exact : (q11EdgeS005G008082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G008082F04LogP1 := by
  have hBridge1 : q11EdgeS005G008082F04LogP1 = N3.frac (473962719491140068225) (4931925725792865746133889) := by simp only [q11EdgeS005G008082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082F04LogY = N3.frac (21770684865) (2220793940417) := by simp only [q11EdgeS005G008082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2220793940417 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2220793940417 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4931925725792865746133889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (21770684865 : Int) * (21770684865 : Int) * (4931925725792865746133889 : Int) = (473962719491140068225 : Int) * 2220793940417 * 2220793940417 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogY) = N3.frac (473962719491140068225) (4931925725792865746133889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F04LogY ^ 2) = (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogY) := pow_two q11EdgeS005G008082F04LogY
  have hBridge10 : (q11EdgeS005G008082F04LogY ^ 2) = N3.frac (473962719491140068225) (4931925725792865746133889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4931925725792865746133889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4931925725792865746133889 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (473962719491140068225 : Int) * (4931925725792865746133889 : Int) = (473962719491140068225 : Int) * 1 * 4931925725792865746133889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082F04LogP0 * (q11EdgeS005G008082F04LogY ^ 2)) = N3.frac (473962719491140068225) (4931925725792865746133889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4931925725792865746133889 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4931925725792865746133889 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (473962719491140068225 : Int) * 4931925725792865746133889 = (473962719491140068225 : Int) * 4931925725792865746133889 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082F04LogP0 * (q11EdgeS005G008082F04LogY ^ 2)) = q11EdgeS005G008082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F04LogY ^ 2) 0 q11EdgeS005G008082F04LogP0 q11EdgeS005G008082F04LogP1 q11EdgeS005G008082F04LogP0_exact hBridge19
theorem q11EdgeS005G008082F04LogP2_exact : (q11EdgeS005G008082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G008082F04LogP2 := by
  have hBridge1 : q11EdgeS005G008082F04LogP2 = N3.frac (224640659467437125532751574166057654650625) (24323891364737485565286728998181498519750314264321) := by simp only [q11EdgeS005G008082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082F04LogP1 = N3.frac (473962719491140068225) (4931925725792865746133889) := by simp only [q11EdgeS005G008082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082F04LogY = N3.frac (21770684865) (2220793940417) := by simp only [q11EdgeS005G008082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2220793940417 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2220793940417 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4931925725792865746133889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (21770684865 : Int) * (21770684865 : Int) * (4931925725792865746133889 : Int) = (473962719491140068225 : Int) * 2220793940417 * 2220793940417 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogY) = N3.frac (473962719491140068225) (4931925725792865746133889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F04LogY ^ 2) = (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogY) := pow_two q11EdgeS005G008082F04LogY
  have hBridge10 : (q11EdgeS005G008082F04LogY ^ 2) = N3.frac (473962719491140068225) (4931925725792865746133889) := hBridge9.trans hBridge8
  have hInt11 : (4931925725792865746133889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4931925725792865746133889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (24323891364737485565286728998181498519750314264321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (473962719491140068225 : Int) * (473962719491140068225 : Int) * (24323891364737485565286728998181498519750314264321 : Int) = (224640659467437125532751574166057654650625 : Int) * 4931925725792865746133889 * 4931925725792865746133889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082F04LogP1 * (q11EdgeS005G008082F04LogY ^ 2)) = N3.frac (224640659467437125532751574166057654650625) (24323891364737485565286728998181498519750314264321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24323891364737485565286728998181498519750314264321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (24323891364737485565286728998181498519750314264321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (224640659467437125532751574166057654650625 : Int) * 24323891364737485565286728998181498519750314264321 = (224640659467437125532751574166057654650625 : Int) * 24323891364737485565286728998181498519750314264321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082F04LogP1 * (q11EdgeS005G008082F04LogY ^ 2)) = q11EdgeS005G008082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F04LogY ^ 2) 1 q11EdgeS005G008082F04LogP1 q11EdgeS005G008082F04LogP2 q11EdgeS005G008082F04LogP1_exact hBridge19
theorem q11EdgeS005G008082F04LogP3_exact : (q11EdgeS005G008082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G008082F04LogP3 := by
  have hBridge1 : q11EdgeS005G008082F04LogP3 = N3.frac (106471297869469620795993321643328341116866924033766451038890625) (119963625573139743207036031825053442064499676823136440865951160675001674369) := by simp only [q11EdgeS005G008082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082F04LogP2 = N3.frac (224640659467437125532751574166057654650625) (24323891364737485565286728998181498519750314264321) := by simp only [q11EdgeS005G008082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082F04LogY = N3.frac (21770684865) (2220793940417) := by simp only [q11EdgeS005G008082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2220793940417 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2220793940417 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4931925725792865746133889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (21770684865 : Int) * (21770684865 : Int) * (4931925725792865746133889 : Int) = (473962719491140068225 : Int) * 2220793940417 * 2220793940417 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogY) = N3.frac (473962719491140068225) (4931925725792865746133889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F04LogY ^ 2) = (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogY) := pow_two q11EdgeS005G008082F04LogY
  have hBridge10 : (q11EdgeS005G008082F04LogY ^ 2) = N3.frac (473962719491140068225) (4931925725792865746133889) := hBridge9.trans hBridge8
  have hInt11 : (24323891364737485565286728998181498519750314264321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4931925725792865746133889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (119963625573139743207036031825053442064499676823136440865951160675001674369 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (224640659467437125532751574166057654650625 : Int) * (473962719491140068225 : Int) * (119963625573139743207036031825053442064499676823136440865951160675001674369 : Int) = (106471297869469620795993321643328341116866924033766451038890625 : Int) * 24323891364737485565286728998181498519750314264321 * 4931925725792865746133889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082F04LogP2 * (q11EdgeS005G008082F04LogY ^ 2)) = N3.frac (106471297869469620795993321643328341116866924033766451038890625) (119963625573139743207036031825053442064499676823136440865951160675001674369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (119963625573139743207036031825053442064499676823136440865951160675001674369 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (119963625573139743207036031825053442064499676823136440865951160675001674369 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (106471297869469620795993321643328341116866924033766451038890625 : Int) * 119963625573139743207036031825053442064499676823136440865951160675001674369 = (106471297869469620795993321643328341116866924033766451038890625 : Int) * 119963625573139743207036031825053442064499676823136440865951160675001674369 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082F04LogP2 * (q11EdgeS005G008082F04LogY ^ 2)) = q11EdgeS005G008082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F04LogY ^ 2) 2 q11EdgeS005G008082F04LogP2 q11EdgeS005G008082F04LogP3 q11EdgeS005G008082F04LogP2_exact hBridge19
theorem q11EdgeS005G008082F04LogP4_exact : (q11EdgeS005G008082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G008082F04LogP4 := by
  have hBridge1 : q11EdgeS005G008082F04LogP4 = N3.frac (50463425885965049059983545734222487564058394648424488713562922335566238690812890625) (591651691123550818041648936284356933317800651475574784577434587403789290177796643576441563453591041) := by simp only [q11EdgeS005G008082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082F04LogP3 = N3.frac (106471297869469620795993321643328341116866924033766451038890625) (119963625573139743207036031825053442064499676823136440865951160675001674369) := by simp only [q11EdgeS005G008082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082F04LogY = N3.frac (21770684865) (2220793940417) := by simp only [q11EdgeS005G008082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2220793940417 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2220793940417 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4931925725792865746133889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (21770684865 : Int) * (21770684865 : Int) * (4931925725792865746133889 : Int) = (473962719491140068225 : Int) * 2220793940417 * 2220793940417 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogY) = N3.frac (473962719491140068225) (4931925725792865746133889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F04LogY ^ 2) = (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogY) := pow_two q11EdgeS005G008082F04LogY
  have hBridge10 : (q11EdgeS005G008082F04LogY ^ 2) = N3.frac (473962719491140068225) (4931925725792865746133889) := hBridge9.trans hBridge8
  have hInt11 : (119963625573139743207036031825053442064499676823136440865951160675001674369 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4931925725792865746133889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (591651691123550818041648936284356933317800651475574784577434587403789290177796643576441563453591041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (106471297869469620795993321643328341116866924033766451038890625 : Int) * (473962719491140068225 : Int) * (591651691123550818041648936284356933317800651475574784577434587403789290177796643576441563453591041 : Int) = (50463425885965049059983545734222487564058394648424488713562922335566238690812890625 : Int) * 119963625573139743207036031825053442064499676823136440865951160675001674369 * 4931925725792865746133889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082F04LogP3 * (q11EdgeS005G008082F04LogY ^ 2)) = N3.frac (50463425885965049059983545734222487564058394648424488713562922335566238690812890625) (591651691123550818041648936284356933317800651475574784577434587403789290177796643576441563453591041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (591651691123550818041648936284356933317800651475574784577434587403789290177796643576441563453591041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (591651691123550818041648936284356933317800651475574784577434587403789290177796643576441563453591041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (50463425885965049059983545734222487564058394648424488713562922335566238690812890625 : Int) * 591651691123550818041648936284356933317800651475574784577434587403789290177796643576441563453591041 = (50463425885965049059983545734222487564058394648424488713562922335566238690812890625 : Int) * 591651691123550818041648936284356933317800651475574784577434587403789290177796643576441563453591041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082F04LogP3 * (q11EdgeS005G008082F04LogY ^ 2)) = q11EdgeS005G008082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F04LogY ^ 2) 3 q11EdgeS005G008082F04LogP3 q11EdgeS005G008082F04LogP4 q11EdgeS005G008082F04LogP3_exact hBridge19
theorem q11EdgeS005G008082F04LogP5_exact : (q11EdgeS005G008082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G008082F04LogP5 := by
  have hBridge1 : q11EdgeS005G008082F04LogP5 = N3.frac (23917782567751589023938300696738732326088243661883173742376273123290841053221056775487087157271962890625) (2917982196161094792378453861068049212926152095929613023275237509899699563947760828529843303474131961782273706590619436888449) := by simp only [q11EdgeS005G008082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082F04LogP4 = N3.frac (50463425885965049059983545734222487564058394648424488713562922335566238690812890625) (591651691123550818041648936284356933317800651475574784577434587403789290177796643576441563453591041) := by simp only [q11EdgeS005G008082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082F04LogY = N3.frac (21770684865) (2220793940417) := by simp only [q11EdgeS005G008082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2220793940417 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2220793940417 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4931925725792865746133889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (21770684865 : Int) * (21770684865 : Int) * (4931925725792865746133889 : Int) = (473962719491140068225 : Int) * 2220793940417 * 2220793940417 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogY) = N3.frac (473962719491140068225) (4931925725792865746133889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F04LogY ^ 2) = (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogY) := pow_two q11EdgeS005G008082F04LogY
  have hBridge10 : (q11EdgeS005G008082F04LogY ^ 2) = N3.frac (473962719491140068225) (4931925725792865746133889) := hBridge9.trans hBridge8
  have hInt11 : (591651691123550818041648936284356933317800651475574784577434587403789290177796643576441563453591041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4931925725792865746133889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2917982196161094792378453861068049212926152095929613023275237509899699563947760828529843303474131961782273706590619436888449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (50463425885965049059983545734222487564058394648424488713562922335566238690812890625 : Int) * (473962719491140068225 : Int) * (2917982196161094792378453861068049212926152095929613023275237509899699563947760828529843303474131961782273706590619436888449 : Int) = (23917782567751589023938300696738732326088243661883173742376273123290841053221056775487087157271962890625 : Int) * 591651691123550818041648936284356933317800651475574784577434587403789290177796643576441563453591041 * 4931925725792865746133889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082F04LogP4 * (q11EdgeS005G008082F04LogY ^ 2)) = N3.frac (23917782567751589023938300696738732326088243661883173742376273123290841053221056775487087157271962890625) (2917982196161094792378453861068049212926152095929613023275237509899699563947760828529843303474131961782273706590619436888449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2917982196161094792378453861068049212926152095929613023275237509899699563947760828529843303474131961782273706590619436888449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2917982196161094792378453861068049212926152095929613023275237509899699563947760828529843303474131961782273706590619436888449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (23917782567751589023938300696738732326088243661883173742376273123290841053221056775487087157271962890625 : Int) * 2917982196161094792378453861068049212926152095929613023275237509899699563947760828529843303474131961782273706590619436888449 = (23917782567751589023938300696738732326088243661883173742376273123290841053221056775487087157271962890625 : Int) * 2917982196161094792378453861068049212926152095929613023275237509899699563947760828529843303474131961782273706590619436888449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082F04LogP4 * (q11EdgeS005G008082F04LogY ^ 2)) = q11EdgeS005G008082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F04LogY ^ 2) 4 q11EdgeS005G008082F04LogP4 q11EdgeS005G008082F04LogP5 q11EdgeS005G008082F04LogP4_exact hBridge19
theorem q11EdgeS005G008082F04LogP6_exact : (q11EdgeS005G008082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G008082F04LogP6 := by
  have hBridge1 : q11EdgeS005G008082F04LogP6 = N3.frac (11336137270009326212472584204535102168272804629555658626753789714411760608775773288759853059169926648136797768356230712890625) (14391271460652467781859501010124758644335550052153872724304333401721626958892350141281925087882347338001866762165172030658379019182896480953511548161) := by simp only [q11EdgeS005G008082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082F04LogP5 = N3.frac (23917782567751589023938300696738732326088243661883173742376273123290841053221056775487087157271962890625) (2917982196161094792378453861068049212926152095929613023275237509899699563947760828529843303474131961782273706590619436888449) := by simp only [q11EdgeS005G008082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082F04LogY = N3.frac (21770684865) (2220793940417) := by simp only [q11EdgeS005G008082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2220793940417 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2220793940417 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4931925725792865746133889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (21770684865 : Int) * (21770684865 : Int) * (4931925725792865746133889 : Int) = (473962719491140068225 : Int) * 2220793940417 * 2220793940417 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogY) = N3.frac (473962719491140068225) (4931925725792865746133889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F04LogY ^ 2) = (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogY) := pow_two q11EdgeS005G008082F04LogY
  have hBridge10 : (q11EdgeS005G008082F04LogY ^ 2) = N3.frac (473962719491140068225) (4931925725792865746133889) := hBridge9.trans hBridge8
  have hInt11 : (2917982196161094792378453861068049212926152095929613023275237509899699563947760828529843303474131961782273706590619436888449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4931925725792865746133889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14391271460652467781859501010124758644335550052153872724304333401721626958892350141281925087882347338001866762165172030658379019182896480953511548161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23917782567751589023938300696738732326088243661883173742376273123290841053221056775487087157271962890625 : Int) * (473962719491140068225 : Int) * (14391271460652467781859501010124758644335550052153872724304333401721626958892350141281925087882347338001866762165172030658379019182896480953511548161 : Int) = (11336137270009326212472584204535102168272804629555658626753789714411760608775773288759853059169926648136797768356230712890625 : Int) * 2917982196161094792378453861068049212926152095929613023275237509899699563947760828529843303474131961782273706590619436888449 * 4931925725792865746133889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082F04LogP5 * (q11EdgeS005G008082F04LogY ^ 2)) = N3.frac (11336137270009326212472584204535102168272804629555658626753789714411760608775773288759853059169926648136797768356230712890625) (14391271460652467781859501010124758644335550052153872724304333401721626958892350141281925087882347338001866762165172030658379019182896480953511548161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14391271460652467781859501010124758644335550052153872724304333401721626958892350141281925087882347338001866762165172030658379019182896480953511548161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (14391271460652467781859501010124758644335550052153872724304333401721626958892350141281925087882347338001866762165172030658379019182896480953511548161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11336137270009326212472584204535102168272804629555658626753789714411760608775773288759853059169926648136797768356230712890625 : Int) * 14391271460652467781859501010124758644335550052153872724304333401721626958892350141281925087882347338001866762165172030658379019182896480953511548161 = (11336137270009326212472584204535102168272804629555658626753789714411760608775773288759853059169926648136797768356230712890625 : Int) * 14391271460652467781859501010124758644335550052153872724304333401721626958892350141281925087882347338001866762165172030658379019182896480953511548161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082F04LogP5 * (q11EdgeS005G008082F04LogY ^ 2)) = q11EdgeS005G008082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F04LogY ^ 2) 5 q11EdgeS005G008082F04LogP5 q11EdgeS005G008082F04LogP6 q11EdgeS005G008082F04LogP5_exact hBridge19
def q11EdgeS005G008082F04LogPositive : QI := ⟨((958043719749 : Rat) / 274877906944), ((1916087439499 : Rat) / 549755813888)⟩
theorem q11EdgeS005G008082F04LogPositive_exact : logPos q11EdgeS005G008082F04LogArgument q11EdgeS005G008082F04LogK = q11EdgeS005G008082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G008082F04LogArgument q11EdgeS005G008082F04LogK q11EdgeS005G008082F04LogDown q11EdgeS005G008082F04LogUp q11EdgeS005G008082F04LogY q11EdgeS005G008082F04LogH0 q11EdgeS005G008082F04LogP6 q11EdgeS005G008082F04LogPositive
    q11EdgeS005G008082F04LogDown_exact q11EdgeS005G008082F04LogUp_exact q11EdgeS005G008082F04LogY_exact q11EdgeS005G008082F04LogH0_exact q11EdgeS005G008082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082F04LogDown = N3.frac (1121282312641) (1099511627776) := by simp only [q11EdgeS005G008082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G008082F04LogUp = N3.frac (560641156321) (549755813888) := by simp only [q11EdgeS005G008082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G008082F04LogY = N3.frac (21770684865) (2220793940417) := by simp only [q11EdgeS005G008082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G008082F04LogH0 = N3.frac (224691826987785480386413109604733000420783018348527571599674559107591756554112098879253021815229026763507763227053834770440348) (224684629104404299013140947302239789395313711386580202792193288262276866423977583796797934367508161057235075407477696640410573) := by simp only [q11EdgeS005G008082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G008082F04LogP6 = N3.frac (11336137270009326212472584204535102168272804629555658626753789714411760608775773288759853059169926648136797768356230712890625) (14391271460652467781859501010124758644335550052153872724304333401721626958892350141281925087882347338001866762165172030658379019182896480953511548161) := by simp only [q11EdgeS005G008082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1121282312641 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G008082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2220793940417 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2220793940417 ≤ (21770684865 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G008082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2220793940417 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (224684629104404299013140947302239789395313711386580202792193288262276866423977583796797934367508161057235075407477696640410573 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (498978262819902184894867988823153247741022946824072129333077878445882196761928342090569696491144595607702551781236525829100359129378828941 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (21770684865 : Int) * (224691826987785480386413109604733000420783018348527571599674559107591756554112098879253021815229026763507763227053834770440348 : Int) * (498978262819902184894867988823153247741022946824072129333077878445882196761928342090569696491144595607702551781236525829100359129378828941 : Int) = (4891694957092179897715238236909346864626779489009306498060238762889195761011372824583937224538321399468978395197224479177036433588933020 : Int) * 2220793940417 * 224684629104404299013140947302239789395313711386580202792193288262276866423977583796797934367508161057235075407477696640410573 := by decide +kernel
  have hBridge21 : (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogH0) = N3.frac (4891694957092179897715238236909346864626779489009306498060238762889195761011372824583937224538321399468978395197224479177036433588933020) (498978262819902184894867988823153247741022946824072129333077878445882196761928342090569696491144595607702551781236525829100359129378828941) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (498978262819902184894867988823153247741022946824072129333077878445882196761928342090569696491144595607702551781236525829100359129378828941 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (498978262819902184894867988823153247741022946824072129333077878445882196761928342090569696491144595607702551781236525829100359129378828941 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (4891694957092179897715238236909346864626779489009306498060238762889195761011372824583937224538321399468978395197224479177036433588933020 : Int) * (498978262819902184894867988823153247741022946824072129333077878445882196761928342090569696491144595607702551781236525829100359129378828941 : Int) = (9783389914184359795430476473818693729253558978018612996120477525778391522022745649167874449076642798937956790394448958354072867177866040 : Int) * 1 * 498978262819902184894867988823153247741022946824072129333077878445882196761928342090569696491144595607702551781236525829100359129378828941 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogH0)) = N3.frac (9783389914184359795430476473818693729253558978018612996120477525778391522022745649167874449076642798937956790394448958354072867177866040) (498978262819902184894867988823153247741022946824072129333077878445882196761928342090569696491144595607702551781236525829100359129378828941) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2220793940417 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (14391271460652467781859501010124758644335550052153872724304333401721626958892350141281925087882347338001866762165172030658379019182896480953511548161 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (31960048454713109095090900839744354562525029237077928865414519260317881745766678747975153075617647162856616254050613764566499072809064307548151700433581259923137 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21770684865 : Int) * (11336137270009326212472584204535102168272804629555658626753789714411760608775773288759853059169926648136797768356230712890625 : Int) * (31960048454713109095090900839744354562525029237077928865414519260317881745766678747975153075617647162856616254050613764566499072809064307548151700433581259923137 : Int) = (246795472091754456582724663169110413136045430939769308940575413816936789063477913716275407614894671541751963625118767909576090087890625 : Int) * 2220793940417 * 14391271460652467781859501010124758644335550052153872724304333401721626958892350141281925087882347338001866762165172030658379019182896480953511548161 := by decide +kernel
  have hBridge31 : (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogP6) = N3.frac (246795472091754456582724663169110413136045430939769308940575413816936789063477913716275407614894671541751963625118767909576090087890625) (31960048454713109095090900839744354562525029237077928865414519260317881745766678747975153075617647162856616254050613764566499072809064307548151700433581259923137) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2220793940417 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2220793940417 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (4931925725792865746133889 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (21770684865 : Int) * (21770684865 : Int) * (4931925725792865746133889 : Int) = (473962719491140068225 : Int) * 2220793940417 * 2220793940417 := by decide +kernel
  have hBridge36 : (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogY) = N3.frac (473962719491140068225) (4931925725792865746133889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G008082F04LogY ^ 2) = (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogY) := pow_two q11EdgeS005G008082F04LogY
  have hBridge38 : (q11EdgeS005G008082F04LogY ^ 2) = N3.frac (473962719491140068225) (4931925725792865746133889) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (4931925725792865746133889 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4931925725792865746133889 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 4931925725792865746133889 - (473962719491140068225 : Int) * 1) * (4931925725792865746133889 : Int) = (4931451763073374606065664 : Int) * 1 * 4931925725792865746133889 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G008082F04LogY ^ 2)) = N3.frac (4931451763073374606065664) (4931925725792865746133889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (31960048454713109095090900839744354562525029237077928865414519260317881745766678747975153075617647162856616254050613764566499072809064307548151700433581259923137 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4931925725792865746133889 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (31956977063876575515027121994275448389123263160879574502059905096933726801438105690938940414349791692832977806536580255169337809976500629786864851469594852851712 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (4931451763073374606065664 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (246795472091754456582724663169110413136045430939769308940575413816936789063477913716275407614894671541751963625118767909576090087890625 : Int) * 4931925725792865746133889 * (31956977063876575515027121994275448389123263160879574502059905096933726801438105690938940414349791692832977806536580255169337809976500629786864851469594852851712 : Int) = (246795472091754456582724663169110413136045430939769308940575413816936789063477913716275407614894671541751963625118767909576090087890625 : Int) * 31960048454713109095090900839744354562525029237077928865414519260317881745766678747975153075617647162856616254050613764566499072809064307548151700433581259923137 * (4931451763073374606065664 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogP6) / ((1 : Rat) - (q11EdgeS005G008082F04LogY ^ 2))) = N3.frac (246795472091754456582724663169110413136045430939769308940575413816936789063477913716275407614894671541751963625118767909576090087890625) (31956977063876575515027121994275448389123263160879574502059905096933726801438105690938940414349791692832977806536580255169337809976500629786864851469594852851712) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (31956977063876575515027121994275448389123263160879574502059905096933726801438105690938940414349791692832977806536580255169337809976500629786864851469594852851712 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (15978488531938287757513560997137724194561631580439787251029952548466863400719052845469470207174895846416488903268290127584668904988250314893432425734797426425856 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (246795472091754456582724663169110413136045430939769308940575413816936789063477913716275407614894671541751963625118767909576090087890625 : Int) * (15978488531938287757513560997137724194561631580439787251029952548466863400719052845469470207174895846416488903268290127584668904988250314893432425734797426425856 : Int) = (246795472091754456582724663169110413136045430939769308940575413816936789063477913716275407614894671541751963625118767909576090087890625 : Int) * 1 * 31956977063876575515027121994275448389123263160879574502059905096933726801438105690938940414349791692832977806536580255169337809976500629786864851469594852851712 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogP6) / ((1 : Rat) - (q11EdgeS005G008082F04LogY ^ 2)))) = N3.frac (246795472091754456582724663169110413136045430939769308940575413816936789063477913716275407614894671541751963625118767909576090087890625) (15978488531938287757513560997137724194561631580439787251029952548466863400719052845469470207174895846416488903268290127584668904988250314893432425734797426425856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS005G008082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G008082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G008082F04LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G008082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((560641156321 : Int) * 1099511627776 - (1121282312641 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G008082F04LogUp - q11EdgeS005G008082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1121282312641 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1121282312641 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1121282312641 : Int) = (1 : Int) * 1099511627776 * (1121282312641 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G008082F04LogUp - q11EdgeS005G008082F04LogDown) / q11EdgeS005G008082F04LogDown) = N3.frac (1) (1121282312641) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (498978262819902184894867988823153247741022946824072129333077878445882196761928342090569696491144595607702551781236525829100359129378828941 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (15978488531938287757513560997137724194561631580439787251029952548466863400719052845469470207174895846416488903268290127584668904988250314893432425734797426425856 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1230343616959248157328544196779604762981245631693863618329306346231948481855367069101149205952466980174069645551658339824019505684095274246794296781579401834790912 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((9783389914184359795430476473818693729253558978018612996120477525778391522022745649167874449076642798937956790394448958354072867177866040 : Int) * 15978488531938287757513560997137724194561631580439787251029952548466863400719052845469470207174895846416488903268290127584668904988250314893432425734797426425856 - (246795472091754456582724663169110413136045430939769308940575413816936789063477913716275407614894671541751963625118767909576090087890625 : Int) * 498978262819902184894867988823153247741022946824072129333077878445882196761928342090569696491144595607702551781236525829100359129378828941) * (1230343616959248157328544196779604762981245631693863618329306346231948481855367069101149205952466980174069645551658339824019505684095274246794296781579401834790912 : Int) = (24123157720569366100570986135458736008282028565785860266338501094947397932436422433285318856272078331605277136097366278999484030431577825385699269319137050247155 : Int) * 498978262819902184894867988823153247741022946824072129333077878445882196761928342090569696491144595607702551781236525829100359129378828941 * 15978488531938287757513560997137724194561631580439787251029952548466863400719052845469470207174895846416488903268290127584668904988250314893432425734797426425856 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogP6) / ((1 : Rat) - (q11EdgeS005G008082F04LogY ^ 2))))) = N3.frac (24123157720569366100570986135458736008282028565785860266338501094947397932436422433285318856272078331605277136097366278999484030431577825385699269319137050247155) (1230343616959248157328544196779604762981245631693863618329306346231948481855367069101149205952466980174069645551658339824019505684095274246794296781579401834790912) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G008082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1230343616959248157328544196779604762981245631693863618329306346231948481855367069101149205952466980174069645551658339824019505684095274246794296781579401834790912 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (117334710784840408070425433805428005502819598359476434548311838744349334893738467130770607562300394074828114085355600340272856300744559693030767133863392051200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((24123157720569366100570986135458736008282028565785860266338501094947397932436422433285318856272078331605277136097366278999484030431577825385699269319137050247155 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1230343616959248157328544196779604762981245631693863618329306346231948481855367069101149205952466980174069645551658339824019505684095274246794296781579401834790912) * (117334710784840408070425433805428005502819598359476434548311838744349334893738467130770607562300394074828114085355600340272856300744559693030767133863392051200000000000000000000 : Int) = (408951683406516096916231193001393626484198919378079364304410357976613440670798426161904666131211056334701214205263151181617527096862822150942492152179417548005095943815200202627 : Int) * 1230343616959248157328544196779604762981245631693863618329306346231948481855367069101149205952466980174069645551658339824019505684095274246794296781579401834790912 * 200000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogP6) / ((1 : Rat) - (q11EdgeS005G008082F04LogY ^ 2))))) + ((q11EdgeS005G008082F04LogK : Rat) * L2.lo)) = N3.frac (408951683406516096916231193001393626484198919378079364304410357976613440670798426161904666131211056334701214205263151181617527096862822150942492152179417548005095943815200202627) (117334710784840408070425433805428005502819598359476434548311838744349334893738467130770607562300394074828114085355600340272856300744559693030767133863392051200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (498978262819902184894867988823153247741022946824072129333077878445882196761928342090569696491144595607702551781236525829100359129378828941 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (15978488531938287757513560997137724194561631580439787251029952548466863400719052845469470207174895846416488903268290127584668904988250314893432425734797426425856 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1230343616959248157328544196779604762981245631693863618329306346231948481855367069101149205952466980174069645551658339824019505684095274246794296781579401834790912 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((9783389914184359795430476473818693729253558978018612996120477525778391522022745649167874449076642798937956790394448958354072867177866040 : Int) * 15978488531938287757513560997137724194561631580439787251029952548466863400719052845469470207174895846416488903268290127584668904988250314893432425734797426425856 + (246795472091754456582724663169110413136045430939769308940575413816936789063477913716275407614894671541751963625118767909576090087890625 : Int) * 498978262819902184894867988823153247741022946824072129333077878445882196761928342090569696491144595607702551781236525829100359129378828941) * (1230343616959248157328544196779604762981245631693863618329306346231948481855367069101149205952466980174069645551658339824019505684095274246794296781579401834790912 : Int) = (24123157720569366100571024141961438138468342305383988309342124045943762656909999281899046664537594107203989442510138972778901460233976093675957344037010585403405 : Int) * 498978262819902184894867988823153247741022946824072129333077878445882196761928342090569696491144595607702551781236525829100359129378828941 * 15978488531938287757513560997137724194561631580439787251029952548466863400719052845469470207174895846416488903268290127584668904988250314893432425734797426425856 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogP6) / ((1 : Rat) - (q11EdgeS005G008082F04LogY ^ 2))))) = N3.frac (24123157720569366100571024141961438138468342305383988309342124045943762656909999281899046664537594107203989442510138972778901460233976093675957344037010585403405) (1230343616959248157328544196779604762981245631693863618329306346231948481855367069101149205952466980174069645551658339824019505684095274246794296781579401834790912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1230343616959248157328544196779604762981245631693863618329306346231948481855367069101149205952466980174069645551658339824019505684095274246794296781579401834790912 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1121282312641 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1230343616959248157328544196779604762981245631693863618329306346231948481855367069101149205952466980174069645551658339824019505684095274246794296781579401834790912 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((24123157720569366100571024141961438138468342305383988309342124045943762656909999281899046664537594107203989442510138972778901460233976093675957344037010585403405 : Int) * 1121282312641 + (1 : Int) * 1230343616959248157328544196779604762981245631693863618329306346231948481855367069101149205952466980174069645551658339824019505684095274246794296781579401834790912) * (1230343616959248157328544196779604762981245631693863618329306346231948481855367069101149205952466980174069645551658339824019505684095274246794296781579401834790912 : Int) = (24123157721666630904526926924447148582107503509425654579649931718791456367730416480471139760050936630820302782282159558044134061770818501387976340822353721933837 : Int) * 1230343616959248157328544196779604762981245631693863618329306346231948481855367069101149205952466980174069645551658339824019505684095274246794296781579401834790912 * 1121282312641 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogP6) / ((1 : Rat) - (q11EdgeS005G008082F04LogY ^ 2))))) + ((q11EdgeS005G008082F04LogUp - q11EdgeS005G008082F04LogDown) / q11EdgeS005G008082F04LogDown)) = N3.frac (24123157721666630904526926924447148582107503509425654579649931718791456367730416480471139760050936630820302782282159558044134061770818501387976340822353721933837) (1230343616959248157328544196779604762981245631693863618329306346231948481855367069101149205952466980174069645551658339824019505684095274246794296781579401834790912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G008082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1230343616959248157328544196779604762981245631693863618329306346231948481855367069101149205952466980174069645551658339824019505684095274246794296781579401834790912 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (117334710784840408070425433805428005502819598359476434548311838744349334893738467130770607562300394074828114085355600340272856300744559693030767133863392051200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((24123157721666630904526926924447148582107503509425654579649931718791456367730416480471139760050936630820302782282159558044134061770818501387976340822353721933837 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1230343616959248157328544196779604762981245631693863618329306346231948481855367069101149205952466980174069645551658339824019505684095274246794296781579401834790912) * (117334710784840408070425433805428005502819598359476434548311838744349334893738467130770607562300394074828114085355600340272856300744559693030767133863392051200000000000000000000 : Int) = (408951683406620740243000798530586041088430581739943246190722619441906693284527953232746032261377653094947564653485037642867355269460471951731598006206564177617127259037739819133 : Int) * 1230343616959248157328544196779604762981245631693863618329306346231948481855367069101149205952466980174069645551658339824019505684095274246794296781579401834790912 * 100000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogP6) / ((1 : Rat) - (q11EdgeS005G008082F04LogY ^ 2))))) + ((q11EdgeS005G008082F04LogUp - q11EdgeS005G008082F04LogDown) / q11EdgeS005G008082F04LogDown)) + ((q11EdgeS005G008082F04LogK : Rat) * L2.hi)) = N3.frac (408951683406620740243000798530586041088430581739943246190722619441906693284527953232746032261377653094947564653485037642867355269460471951731598006206564177617127259037739819133) (117334710784840408070425433805428005502819598359476434548311838744349334893738467130770607562300394074828114085355600340272856300744559693030767133863392051200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (117334710784840408070425433805428005502819598359476434548311838744349334893738467130770607562300394074828114085355600340272856300744559693030767133863392051200000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3832174878996 : Int) * 117334710784840408070425433805428005502819598359476434548311838744349334893738467130770607562300394074828114085355600340272856300744559693030767133863392051200000000000000000000 ≤ (408951683406516096916231193001393626484198919378079364304410357976613440670798426161904666131211056334701214205263151181617527096862822150942492152179417548005095943815200202627 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (408951683406516096916231193001393626484198919378079364304410357976613440670798426161904666131211056334701214205263151181617527096862822150942492152179417548005095943815200202627 : Int) * 1099511627776 < ((3832174878996 : Int)+1) * 117334710784840408070425433805428005502819598359476434548311838744349334893738467130770607562300394074828114085355600340272856300744559693030767133863392051200000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogP6) / ((1 : Rat) - (q11EdgeS005G008082F04LogY ^ 2))))) + ((q11EdgeS005G008082F04LogK : Rat) * L2.lo))) = N3.frac (3832174878996) 1099511627776 := root129_rdn_cert (3832174878996 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (117334710784840408070425433805428005502819598359476434548311838744349334893738467130770607562300394074828114085355600340272856300744559693030767133863392051200000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3832174878998 : Int)-1) * 117334710784840408070425433805428005502819598359476434548311838744349334893738467130770607562300394074828114085355600340272856300744559693030767133863392051200000000000000000000 < (408951683406620740243000798530586041088430581739943246190722619441906693284527953232746032261377653094947564653485037642867355269460471951731598006206564177617127259037739819133 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (408951683406620740243000798530586041088430581739943246190722619441906693284527953232746032261377653094947564653485037642867355269460471951731598006206564177617127259037739819133 : Int) * 1099511627776 ≤ (3832174878998 : Int) * 117334710784840408070425433805428005502819598359476434548311838744349334893738467130770607562300394074828114085355600340272856300744559693030767133863392051200000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogP6) / ((1 : Rat) - (q11EdgeS005G008082F04LogY ^ 2))))) + ((q11EdgeS005G008082F04LogUp - q11EdgeS005G008082F04LogDown) / q11EdgeS005G008082F04LogDown)) + ((q11EdgeS005G008082F04LogK : Rat) * L2.hi))) = N3.frac (3832174878998) 1099511627776 := root129_rup_cert (3832174878998 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G008082F04LogPositive.lo = N3.frac (958043719749) (274877906944) := by simp only [q11EdgeS005G008082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G008082F04LogPositive.hi = N3.frac (1916087439499) (549755813888) := by simp only [q11EdgeS005G008082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3832174878996 : Int) * 274877906944 = (958043719749 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogP6) / ((1 : Rat) - (q11EdgeS005G008082F04LogY ^ 2))))) + ((q11EdgeS005G008082F04LogK : Rat) * L2.lo))) = q11EdgeS005G008082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3832174878998 : Int) * 549755813888 = (1916087439499 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082F04LogY * q11EdgeS005G008082F04LogP6) / ((1 : Rat) - (q11EdgeS005G008082F04LogY ^ 2))))) + ((q11EdgeS005G008082F04LogUp - q11EdgeS005G008082F04LogDown) / q11EdgeS005G008082F04LogDown)) + ((q11EdgeS005G008082F04LogK : Rat) * L2.hi))) = q11EdgeS005G008082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G008082F04LogValue : QI := ⟨((958043719749 : Rat) / 274877906944), ((1916087439499 : Rat) / 549755813888)⟩
theorem q11EdgeS005G008082F04LogValue_exact : logI q11EdgeS005G008082F04LogArgument = q11EdgeS005G008082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G008082F04LogArgument q11EdgeS005G008082F04LogK q11EdgeS005G008082F04LogPositive q11EdgeS005G008082F04LogValue q11EdgeS005G008082F04LogK_exact q11EdgeS005G008082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082F04LogArgument = N3.frac (214351883442843703214067331498577746903129481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (6568439143957869066222210014274762025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 6568439143957869066222210014274762025000000 < (214351883442843703214067331498577746903129481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G008082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082F04LogPositive.lo = N3.frac (958043719749) (274877906944) := by simp only [q11EdgeS005G008082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G008082F04LogPositive.hi = N3.frac (1916087439499) (549755813888) := by simp only [q11EdgeS005G008082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G008082F04LogValue.lo = N3.frac (958043719749) (274877906944) := by simp only [q11EdgeS005G008082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G008082F04LogValue.hi = N3.frac (1916087439499) (549755813888) := by simp only [q11EdgeS005G008082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (958043719749 : Int) * 274877906944 = (958043719749 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G008082F04LogPositive.lo = q11EdgeS005G008082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1916087439499 : Int) * 549755813888 = (1916087439499 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G008082F04LogPositive.hi = q11EdgeS005G008082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G008082F04AtanMagnitude : Rat := ((14343837767871665642941 : Rat) / 2933632821575000000000)
def q11EdgeS005G008082F04AtanReduced : Rat := ((2933632821575000000000 : Rat) / 14343837767871665642941)
def q11EdgeS005G008082F04AtanRatio : Rat := ((-2609306481571665642941 : Rat) / 60308983893061662571764)
def q11EdgeS005G008082F04AtanDown : Rat := ((-11892767179 : Rat) / 274877906944)
def q11EdgeS005G008082F04AtanUp : Rat := ((-47571068715 : Rat) / 1099511627776)
def q11EdgeS005G008082F04AtanIndex : Nat := 1
theorem q11EdgeS005G008082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G008082F04AtanArgument = q11EdgeS005G008082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G008082F04AtanArgument = N3.frac (14343837767871665642941) (2933632821575000000000) := by simp only [q11EdgeS005G008082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 2933632821575000000000 ≤ (14343837767871665642941 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G008082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G008082F04AtanMagnitude = N3.frac (14343837767871665642941) (2933632821575000000000) := by simp only [q11EdgeS005G008082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (14343837767871665642941 : Int) * 2933632821575000000000 = (14343837767871665642941 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G008082F04AtanArgument = q11EdgeS005G008082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G008082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G008082F04AtanMagnitude = q11EdgeS005G008082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G008082F04AtanMagnitude = N3.frac (14343837767871665642941) (2933632821575000000000) := by simp only [q11EdgeS005G008082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 2933632821575000000000 < (14343837767871665642941 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G008082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (14343837767871665642941 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (14343837767871665642941 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 2933632821575000000000 * (14343837767871665642941 : Int) = (2933632821575000000000 : Int) * 1 * (14343837767871665642941 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G008082F04AtanMagnitude) = N3.frac (2933632821575000000000) (14343837767871665642941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G008082F04AtanReduced = N3.frac (2933632821575000000000) (14343837767871665642941) := by simp only [q11EdgeS005G008082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (14343837767871665642941 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (14343837767871665642941 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2933632821575000000000 : Int) * 14343837767871665642941 = (2933632821575000000000 : Int) * 14343837767871665642941 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G008082F04AtanMagnitude) = q11EdgeS005G008082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G008082F04AtanIndex_exact : atIdx q11EdgeS005G008082F04AtanReduced = q11EdgeS005G008082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G008082F04AtanReduced = N3.frac (2933632821575000000000) (14343837767871665642941) := by simp only [q11EdgeS005G008082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (14343837767871665642941 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 14343837767871665642941 ≤ (2933632821575000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G008082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (14343837767871665642941 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (2933632821575000000000 : Int) * 8 < (3 : Int) * 14343837767871665642941 := by decide +kernel
  have hBridge25 : q11EdgeS005G008082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G008082F04AtanIndex]
theorem q11EdgeS005G008082F04AtanRatio_exact : (q11EdgeS005G008082F04AtanReduced - (q11EdgeS005G008082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G008082F04AtanReduced * ((q11EdgeS005G008082F04AtanIndex : Rat) / 4)) = q11EdgeS005G008082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G008082F04AtanReduced = N3.frac (2933632821575000000000) (14343837767871665642941) := by simp only [q11EdgeS005G008082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G008082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G008082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G008082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G008082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14343837767871665642941 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (57375351071486662571764 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((2933632821575000000000 : Int) * 4 - (1 : Int) * 14343837767871665642941) * (57375351071486662571764 : Int) = (-2609306481571665642941 : Int) * 14343837767871665642941 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G008082F04AtanReduced - ((q11EdgeS005G008082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2609306481571665642941) (57375351071486662571764) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14343837767871665642941 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14343837767871665642941 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2933632821575000000000 : Int) * (1 : Int) * (14343837767871665642941 : Int) = (733408205393750000000 : Int) * 14343837767871665642941 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082F04AtanReduced * ((q11EdgeS005G008082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (733408205393750000000) (14343837767871665642941) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (14343837767871665642941 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14343837767871665642941 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 14343837767871665642941 + (733408205393750000000 : Int) * 1) * (14343837767871665642941 : Int) = (15077245973265415642941 : Int) * 1 * 14343837767871665642941 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G008082F04AtanReduced * ((q11EdgeS005G008082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (15077245973265415642941) (14343837767871665642941) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (57375351071486662571764 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (14343837767871665642941 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (60308983893061662571764 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15077245973265415642941 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-2609306481571665642941 : Int) * 14343837767871665642941 * (60308983893061662571764 : Int) = (-2609306481571665642941 : Int) * 57375351071486662571764 * (15077245973265415642941 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G008082F04AtanReduced - ((q11EdgeS005G008082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G008082F04AtanReduced * ((q11EdgeS005G008082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2609306481571665642941) (60308983893061662571764) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G008082F04AtanRatio = N3.frac (-2609306481571665642941) (60308983893061662571764) := by simp only [q11EdgeS005G008082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (60308983893061662571764 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (60308983893061662571764 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-2609306481571665642941 : Int) * 60308983893061662571764 = (-2609306481571665642941 : Int) * 60308983893061662571764 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G008082F04AtanReduced - ((q11EdgeS005G008082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G008082F04AtanReduced * ((q11EdgeS005G008082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G008082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G008082F04AtanDown_exact : rdn q11EdgeS005G008082F04AtanRatio = q11EdgeS005G008082F04AtanDown := by
  have hBridge1 : q11EdgeS005G008082F04AtanRatio = N3.frac (-2609306481571665642941) (60308983893061662571764) := by simp only [q11EdgeS005G008082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (60308983893061662571764 : Nat) := by decide +kernel
  have hInt3 : (-47571068716 : Int) * 60308983893061662571764 ≤ (-2609306481571665642941 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2609306481571665642941 : Int) * 1099511627776 < ((-47571068716 : Int)+1) * 60308983893061662571764 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G008082F04AtanRatio) = N3.frac (-47571068716) 1099511627776 := root129_rdn_cert (-47571068716 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G008082F04AtanDown = N3.frac (-11892767179) (274877906944) := by simp only [q11EdgeS005G008082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-47571068716 : Int) * 274877906944 = (-11892767179 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G008082F04AtanRatio) = q11EdgeS005G008082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G008082F04AtanUp_exact : rup q11EdgeS005G008082F04AtanRatio = q11EdgeS005G008082F04AtanUp := by
  have hBridge1 : q11EdgeS005G008082F04AtanRatio = N3.frac (-2609306481571665642941) (60308983893061662571764) := by simp only [q11EdgeS005G008082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (60308983893061662571764 : Nat) := by decide +kernel
  have hInt3 : ((-47571068715 : Int)-1) * 60308983893061662571764 < (-2609306481571665642941 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2609306481571665642941 : Int) * 1099511627776 ≤ (-47571068715 : Int) * 60308983893061662571764 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G008082F04AtanRatio) = N3.frac (-47571068715) 1099511627776 := root129_rup_cert (-47571068715 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G008082F04AtanUp = N3.frac (-47571068715) (1099511627776) := by simp only [q11EdgeS005G008082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-47571068715 : Int) * 1099511627776 = (-47571068715 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G008082F04AtanRatio) = q11EdgeS005G008082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G008082F04AtanH0 : Rat := ((8527678590142998292274306653847984978580621506326504616477099456022850302472277597178623852907792337673716553025214333 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G008082F04AtanH1 : Rat := ((37602200990808636484106684826928873570975098243650729979740173320476819392030035564577999822427 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G008082F04AtanH2 : Rat := ((298532773159748201519964374731017802252369828686974522127696792992382733 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G008082F04AtanH3 : Rat := ((564368467132373326639371297577842001516838448655 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G008082F04AtanH4 : Rat := ((829863559784492461048127 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G008082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G008082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G008082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G008082F04AtanP1 : Rat := ((141437911173899618041 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G008082F04AtanP2 : Rat := ((20004682717235918429074981856805692677681 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G008082F04AtanP3 : Rat := ((2829420537222458680333487318291470399086711877394156425642921 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G008082F04AtanP4 : Rat := ((400187330617277448730531817201036025517564930906954639167623403002740779755537761 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G008082F04AtanP5 : Rat := ((56601660120766486795047955233510845831004876181324270356763400417181471119043585673079792992452346201 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G008082F04AtanP6 : Rat := ((8005620576456226686588461918861600895565991771342747216000629348866849916540554956934087246944534511221037511248197412241 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G008082F04AtanH6_exact : hsum (-q11EdgeS005G008082F04AtanDown ^ 2) 6 0 = q11EdgeS005G008082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G008082F04AtanDown = N3.frac (-11892767179) (274877906944) := by simp only [q11EdgeS005G008082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11892767179 : Int) * (-11892767179 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (141437911173899618041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G008082F04AtanDown * q11EdgeS005G008082F04AtanDown) = N3.frac (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F04AtanDown ^ 2) = (q11EdgeS005G008082F04AtanDown * q11EdgeS005G008082F04AtanDown) := pow_two q11EdgeS005G008082F04AtanDown
  have hBridge8 : (q11EdgeS005G008082F04AtanDown ^ 2) = N3.frac (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082F04AtanDown ^ 2)) = N3.frac (-141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G008082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G008082F04AtanH5_exact : hsum (-q11EdgeS005G008082F04AtanDown ^ 2) 5 1 = q11EdgeS005G008082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G008082F04AtanDown = N3.frac (-11892767179) (274877906944) := by simp only [q11EdgeS005G008082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11892767179 : Int) * (-11892767179 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (141437911173899618041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G008082F04AtanDown * q11EdgeS005G008082F04AtanDown) = N3.frac (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F04AtanDown ^ 2) = (q11EdgeS005G008082F04AtanDown * q11EdgeS005G008082F04AtanDown) := pow_two q11EdgeS005G008082F04AtanDown
  have hBridge8 : (q11EdgeS005G008082F04AtanDown ^ 2) = N3.frac (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082F04AtanDown ^ 2)) = N3.frac (-141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-141437911173899618041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G008082F04AtanDown ^ 2)) * q11EdgeS005G008082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G008082F04AtanDown ^ 2)) * q11EdgeS005G008082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G008082F04AtanDown ^ 2)) * q11EdgeS005G008082F04AtanH6)) = q11EdgeS005G008082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082F04AtanDown ^ 2) 5 0 q11EdgeS005G008082F04AtanH6 q11EdgeS005G008082F04AtanH5 q11EdgeS005G008082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e51617cdab53f7dd : q11EdgeS005G008082F04AtanH4 = N3.frac (829863559784492461048127) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G008082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F04AtanH4_exact : hsum (-q11EdgeS005G008082F04AtanDown ^ 2) 4 2 = q11EdgeS005G008082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G008082F04AtanDown = N3.frac (-11892767179) (274877906944) := by simp only [q11EdgeS005G008082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11892767179 : Int) * (-11892767179 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (141437911173899618041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G008082F04AtanDown * q11EdgeS005G008082F04AtanDown) = N3.frac (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F04AtanDown ^ 2) = (q11EdgeS005G008082F04AtanDown * q11EdgeS005G008082F04AtanDown) := pow_two q11EdgeS005G008082F04AtanDown
  have hBridge8 : (q11EdgeS005G008082F04AtanDown ^ 2) = N3.frac (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082F04AtanDown ^ 2)) = N3.frac (-141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082F04AtanH4 = N3.frac (829863559784492461048127) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e51617cdab53f7dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-141437911173899618041 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-141437911173899618041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G008082F04AtanDown ^ 2)) * q11EdgeS005G008082F04AtanH5) = N3.frac (-141437911173899618041) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-141437911173899618041 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829863559784492461048127 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G008082F04AtanDown ^ 2)) * q11EdgeS005G008082F04AtanH5)) = N3.frac (829863559784492461048127) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829863559784492461048127 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829863559784492461048127 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G008082F04AtanDown ^ 2)) * q11EdgeS005G008082F04AtanH5)) = q11EdgeS005G008082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082F04AtanDown ^ 2) 4 1 q11EdgeS005G008082F04AtanH5 q11EdgeS005G008082F04AtanH4 q11EdgeS005G008082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ee0d47b4f6c9e217 : q11EdgeS005G008082F04AtanH3 = N3.frac (564368467132373326639371297577842001516838448655) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G008082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F04AtanH3_exact : hsum (-q11EdgeS005G008082F04AtanDown ^ 2) 3 3 = q11EdgeS005G008082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G008082F04AtanDown = N3.frac (-11892767179) (274877906944) := by simp only [q11EdgeS005G008082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11892767179 : Int) * (-11892767179 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (141437911173899618041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G008082F04AtanDown * q11EdgeS005G008082F04AtanDown) = N3.frac (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F04AtanDown ^ 2) = (q11EdgeS005G008082F04AtanDown * q11EdgeS005G008082F04AtanDown) := pow_two q11EdgeS005G008082F04AtanDown
  have hBridge8 : (q11EdgeS005G008082F04AtanDown ^ 2) = N3.frac (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082F04AtanDown ^ 2)) = N3.frac (-141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082F04AtanH3 = N3.frac (564368467132373326639371297577842001516838448655) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ee0d47b4f6c9e217
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082F04AtanH4 = N3.frac (829863559784492461048127) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e51617cdab53f7dd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-141437911173899618041 : Int) * (829863559784492461048127 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-117374168455255179958563760594010355818459207 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082F04AtanDown ^ 2)) * q11EdgeS005G008082F04AtanH4) = N3.frac (-117374168455255179958563760594010355818459207) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-117374168455255179958563760594010355818459207 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564368467132373326639371297577842001516838448655 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G008082F04AtanDown ^ 2)) * q11EdgeS005G008082F04AtanH4)) = N3.frac (564368467132373326639371297577842001516838448655) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564368467132373326639371297577842001516838448655 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564368467132373326639371297577842001516838448655 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G008082F04AtanDown ^ 2)) * q11EdgeS005G008082F04AtanH4)) = q11EdgeS005G008082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082F04AtanDown ^ 2) 3 2 q11EdgeS005G008082F04AtanH4 q11EdgeS005G008082F04AtanH3 q11EdgeS005G008082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5b13c27bfa10d85a : q11EdgeS005G008082F04AtanH2 = N3.frac (298532773159748201519964374731017802252369828686974522127696792992382733) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G008082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F04AtanH2_exact : hsum (-q11EdgeS005G008082F04AtanDown ^ 2) 2 4 = q11EdgeS005G008082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G008082F04AtanDown = N3.frac (-11892767179) (274877906944) := by simp only [q11EdgeS005G008082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11892767179 : Int) * (-11892767179 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (141437911173899618041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G008082F04AtanDown * q11EdgeS005G008082F04AtanDown) = N3.frac (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F04AtanDown ^ 2) = (q11EdgeS005G008082F04AtanDown * q11EdgeS005G008082F04AtanDown) := pow_two q11EdgeS005G008082F04AtanDown
  have hBridge8 : (q11EdgeS005G008082F04AtanDown ^ 2) = N3.frac (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082F04AtanDown ^ 2)) = N3.frac (-141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082F04AtanH2 = N3.frac (298532773159748201519964374731017802252369828686974522127696792992382733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5b13c27bfa10d85a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082F04AtanH3 = N3.frac (564368467132373326639371297577842001516838448655) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ee0d47b4f6c9e217
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-141437911173899618041 : Int) * (564368467132373326639371297577842001516838448655 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-79823097123618504660697710771172531383765734031069108556007490184855 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082F04AtanDown ^ 2)) * q11EdgeS005G008082F04AtanH3) = N3.frac (-79823097123618504660697710771172531383765734031069108556007490184855) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-79823097123618504660697710771172531383765734031069108556007490184855 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298532773159748201519964374731017802252369828686974522127696792992382733 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G008082F04AtanDown ^ 2)) * q11EdgeS005G008082F04AtanH3)) = N3.frac (298532773159748201519964374731017802252369828686974522127696792992382733) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298532773159748201519964374731017802252369828686974522127696792992382733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298532773159748201519964374731017802252369828686974522127696792992382733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G008082F04AtanDown ^ 2)) * q11EdgeS005G008082F04AtanH3)) = q11EdgeS005G008082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082F04AtanDown ^ 2) 2 3 q11EdgeS005G008082F04AtanH3 q11EdgeS005G008082F04AtanH2 q11EdgeS005G008082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_44761dd1e6fc29bf : q11EdgeS005G008082F04AtanH1 = N3.frac (37602200990808636484106684826928873570975098243650729979740173320476819392030035564577999822427) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G008082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F04AtanH1_exact : hsum (-q11EdgeS005G008082F04AtanDown ^ 2) 1 5 = q11EdgeS005G008082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G008082F04AtanDown = N3.frac (-11892767179) (274877906944) := by simp only [q11EdgeS005G008082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11892767179 : Int) * (-11892767179 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (141437911173899618041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G008082F04AtanDown * q11EdgeS005G008082F04AtanDown) = N3.frac (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F04AtanDown ^ 2) = (q11EdgeS005G008082F04AtanDown * q11EdgeS005G008082F04AtanDown) := pow_two q11EdgeS005G008082F04AtanDown
  have hBridge8 : (q11EdgeS005G008082F04AtanDown ^ 2) = N3.frac (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082F04AtanDown ^ 2)) = N3.frac (-141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082F04AtanH1 = N3.frac (37602200990808636484106684826928873570975098243650729979740173320476819392030035564577999822427) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_44761dd1e6fc29bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082F04AtanH2 = N3.frac (298532773159748201519964374731017802252369828686974522127696792992382733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5b13c27bfa10d85a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-141437911173899618041 : Int) * (298532773159748201519964374731017802252369828686974522127696792992382733 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-42223851852666390134191494876434845256037671295771932015702183592147027596426765691183686053 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082F04AtanDown ^ 2)) * q11EdgeS005G008082F04AtanH2) = N3.frac (-42223851852666390134191494876434845256037671295771932015702183592147027596426765691183686053) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-42223851852666390134191494876434845256037671295771932015702183592147027596426765691183686053 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37602200990808636484106684826928873570975098243650729979740173320476819392030035564577999822427 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G008082F04AtanDown ^ 2)) * q11EdgeS005G008082F04AtanH2)) = N3.frac (37602200990808636484106684826928873570975098243650729979740173320476819392030035564577999822427) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37602200990808636484106684826928873570975098243650729979740173320476819392030035564577999822427 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37602200990808636484106684826928873570975098243650729979740173320476819392030035564577999822427 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G008082F04AtanDown ^ 2)) * q11EdgeS005G008082F04AtanH2)) = q11EdgeS005G008082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082F04AtanDown ^ 2) 1 4 q11EdgeS005G008082F04AtanH2 q11EdgeS005G008082F04AtanH1 q11EdgeS005G008082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_51be968749b9c4d9 : q11EdgeS005G008082F04AtanH0 = N3.frac (8527678590142998292274306653847984978580621506326504616477099456022850302472277597178623852907792337673716553025214333) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G008082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F04AtanH0_exact : hsum (-q11EdgeS005G008082F04AtanDown ^ 2) 0 6 = q11EdgeS005G008082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G008082F04AtanDown = N3.frac (-11892767179) (274877906944) := by simp only [q11EdgeS005G008082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11892767179 : Int) * (-11892767179 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (141437911173899618041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G008082F04AtanDown * q11EdgeS005G008082F04AtanDown) = N3.frac (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F04AtanDown ^ 2) = (q11EdgeS005G008082F04AtanDown * q11EdgeS005G008082F04AtanDown) := pow_two q11EdgeS005G008082F04AtanDown
  have hBridge8 : (q11EdgeS005G008082F04AtanDown ^ 2) = N3.frac (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082F04AtanDown ^ 2)) = N3.frac (-141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082F04AtanH0 = N3.frac (8527678590142998292274306653847984978580621506326504616477099456022850302472277597178623852907792337673716553025214333) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_51be968749b9c4d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082F04AtanH1 = N3.frac (37602200990808636484106684826928873570975098243650729979740173320476819392030035564577999822427) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_44761dd1e6fc29bf
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-141437911173899618041 : Int) * (37602200990808636484106684826928873570975098243650729979740173320476819392030035564577999822427 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-5318376763681112134872967839366386081959529433668677550452834334113818667587075855778182915722205788468821125605507 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082F04AtanDown ^ 2)) * q11EdgeS005G008082F04AtanH1) = N3.frac (-5318376763681112134872967839366386081959529433668677550452834334113818667587075855778182915722205788468821125605507) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-5318376763681112134872967839366386081959529433668677550452834334113818667587075855778182915722205788468821125605507 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8527678590142998292274306653847984978580621506326504616477099456022850302472277597178623852907792337673716553025214333 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G008082F04AtanDown ^ 2)) * q11EdgeS005G008082F04AtanH1)) = N3.frac (8527678590142998292274306653847984978580621506326504616477099456022850302472277597178623852907792337673716553025214333) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8527678590142998292274306653847984978580621506326504616477099456022850302472277597178623852907792337673716553025214333 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8527678590142998292274306653847984978580621506326504616477099456022850302472277597178623852907792337673716553025214333 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G008082F04AtanDown ^ 2)) * q11EdgeS005G008082F04AtanH1)) = q11EdgeS005G008082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082F04AtanDown ^ 2) 0 5 q11EdgeS005G008082F04AtanH1 q11EdgeS005G008082F04AtanH0 q11EdgeS005G008082F04AtanH1_exact hBridge33
theorem q11EdgeS005G008082F04AtanP0_exact : (q11EdgeS005G008082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G008082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G008082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G008082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e7c5f8debdca37f6 : q11EdgeS005G008082F04AtanP1 = N3.frac (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G008082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F04AtanP1_exact : (q11EdgeS005G008082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G008082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G008082F04AtanP1 = N3.frac (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e7c5f8debdca37f6
  have hBridge2 : q11EdgeS005G008082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082F04AtanDown = N3.frac (-11892767179) (274877906944) := by simp only [q11EdgeS005G008082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11892767179 : Int) * (-11892767179 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (141437911173899618041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G008082F04AtanDown * q11EdgeS005G008082F04AtanDown) = N3.frac (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F04AtanDown ^ 2) = (q11EdgeS005G008082F04AtanDown * q11EdgeS005G008082F04AtanDown) := pow_two q11EdgeS005G008082F04AtanDown
  have hBridge10 : (q11EdgeS005G008082F04AtanDown ^ 2) = N3.frac (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (141437911173899618041 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (141437911173899618041 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082F04AtanP0 * (q11EdgeS005G008082F04AtanDown ^ 2)) = N3.frac (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (141437911173899618041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (141437911173899618041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082F04AtanP0 * (q11EdgeS005G008082F04AtanDown ^ 2)) = q11EdgeS005G008082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F04AtanDown ^ 2) 0 q11EdgeS005G008082F04AtanP0 q11EdgeS005G008082F04AtanP1 q11EdgeS005G008082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4216a38d2285616e : q11EdgeS005G008082F04AtanP2 = N3.frac (20004682717235918429074981856805692677681) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G008082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F04AtanP2_exact : (q11EdgeS005G008082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G008082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G008082F04AtanP2 = N3.frac (20004682717235918429074981856805692677681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4216a38d2285616e
  have hBridge2 : q11EdgeS005G008082F04AtanP1 = N3.frac (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e7c5f8debdca37f6
  have hBridge3 : q11EdgeS005G008082F04AtanDown = N3.frac (-11892767179) (274877906944) := by simp only [q11EdgeS005G008082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11892767179 : Int) * (-11892767179 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (141437911173899618041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G008082F04AtanDown * q11EdgeS005G008082F04AtanDown) = N3.frac (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F04AtanDown ^ 2) = (q11EdgeS005G008082F04AtanDown * q11EdgeS005G008082F04AtanDown) := pow_two q11EdgeS005G008082F04AtanDown
  have hBridge10 : (q11EdgeS005G008082F04AtanDown ^ 2) = N3.frac (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (141437911173899618041 : Int) * (141437911173899618041 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (20004682717235918429074981856805692677681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082F04AtanP1 * (q11EdgeS005G008082F04AtanDown ^ 2)) = N3.frac (20004682717235918429074981856805692677681) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20004682717235918429074981856805692677681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (20004682717235918429074981856805692677681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082F04AtanP1 * (q11EdgeS005G008082F04AtanDown ^ 2)) = q11EdgeS005G008082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F04AtanDown ^ 2) 1 q11EdgeS005G008082F04AtanP1 q11EdgeS005G008082F04AtanP2 q11EdgeS005G008082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_72a9108bf9683310 : q11EdgeS005G008082F04AtanP3 = N3.frac (2829420537222458680333487318291470399086711877394156425642921) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G008082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F04AtanP3_exact : (q11EdgeS005G008082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G008082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G008082F04AtanP3 = N3.frac (2829420537222458680333487318291470399086711877394156425642921) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_72a9108bf9683310
  have hBridge2 : q11EdgeS005G008082F04AtanP2 = N3.frac (20004682717235918429074981856805692677681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4216a38d2285616e
  have hBridge3 : q11EdgeS005G008082F04AtanDown = N3.frac (-11892767179) (274877906944) := by simp only [q11EdgeS005G008082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11892767179 : Int) * (-11892767179 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (141437911173899618041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G008082F04AtanDown * q11EdgeS005G008082F04AtanDown) = N3.frac (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F04AtanDown ^ 2) = (q11EdgeS005G008082F04AtanDown * q11EdgeS005G008082F04AtanDown) := pow_two q11EdgeS005G008082F04AtanDown
  have hBridge10 : (q11EdgeS005G008082F04AtanDown ^ 2) = N3.frac (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20004682717235918429074981856805692677681 : Int) * (141437911173899618041 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (2829420537222458680333487318291470399086711877394156425642921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082F04AtanP2 * (q11EdgeS005G008082F04AtanDown ^ 2)) = N3.frac (2829420537222458680333487318291470399086711877394156425642921) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2829420537222458680333487318291470399086711877394156425642921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (2829420537222458680333487318291470399086711877394156425642921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082F04AtanP2 * (q11EdgeS005G008082F04AtanDown ^ 2)) = q11EdgeS005G008082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F04AtanDown ^ 2) 2 q11EdgeS005G008082F04AtanP2 q11EdgeS005G008082F04AtanP3 q11EdgeS005G008082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a828f4af7cd36591 : q11EdgeS005G008082F04AtanP4 = N3.frac (400187330617277448730531817201036025517564930906954639167623403002740779755537761) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G008082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F04AtanP4_exact : (q11EdgeS005G008082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G008082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G008082F04AtanP4 = N3.frac (400187330617277448730531817201036025517564930906954639167623403002740779755537761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a828f4af7cd36591
  have hBridge2 : q11EdgeS005G008082F04AtanP3 = N3.frac (2829420537222458680333487318291470399086711877394156425642921) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_72a9108bf9683310
  have hBridge3 : q11EdgeS005G008082F04AtanDown = N3.frac (-11892767179) (274877906944) := by simp only [q11EdgeS005G008082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11892767179 : Int) * (-11892767179 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (141437911173899618041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G008082F04AtanDown * q11EdgeS005G008082F04AtanDown) = N3.frac (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F04AtanDown ^ 2) = (q11EdgeS005G008082F04AtanDown * q11EdgeS005G008082F04AtanDown) := pow_two q11EdgeS005G008082F04AtanDown
  have hBridge10 : (q11EdgeS005G008082F04AtanDown ^ 2) = N3.frac (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2829420537222458680333487318291470399086711877394156425642921 : Int) * (141437911173899618041 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (400187330617277448730531817201036025517564930906954639167623403002740779755537761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082F04AtanP3 * (q11EdgeS005G008082F04AtanDown ^ 2)) = N3.frac (400187330617277448730531817201036025517564930906954639167623403002740779755537761) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (400187330617277448730531817201036025517564930906954639167623403002740779755537761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (400187330617277448730531817201036025517564930906954639167623403002740779755537761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082F04AtanP3 * (q11EdgeS005G008082F04AtanDown ^ 2)) = q11EdgeS005G008082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F04AtanDown ^ 2) 3 q11EdgeS005G008082F04AtanP3 q11EdgeS005G008082F04AtanP4 q11EdgeS005G008082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9324380de205f3ba : q11EdgeS005G008082F04AtanP5 = N3.frac (56601660120766486795047955233510845831004876181324270356763400417181471119043585673079792992452346201) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G008082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F04AtanP5_exact : (q11EdgeS005G008082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G008082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G008082F04AtanP5 = N3.frac (56601660120766486795047955233510845831004876181324270356763400417181471119043585673079792992452346201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9324380de205f3ba
  have hBridge2 : q11EdgeS005G008082F04AtanP4 = N3.frac (400187330617277448730531817201036025517564930906954639167623403002740779755537761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a828f4af7cd36591
  have hBridge3 : q11EdgeS005G008082F04AtanDown = N3.frac (-11892767179) (274877906944) := by simp only [q11EdgeS005G008082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11892767179 : Int) * (-11892767179 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (141437911173899618041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G008082F04AtanDown * q11EdgeS005G008082F04AtanDown) = N3.frac (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F04AtanDown ^ 2) = (q11EdgeS005G008082F04AtanDown * q11EdgeS005G008082F04AtanDown) := pow_two q11EdgeS005G008082F04AtanDown
  have hBridge10 : (q11EdgeS005G008082F04AtanDown ^ 2) = N3.frac (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (400187330617277448730531817201036025517564930906954639167623403002740779755537761 : Int) * (141437911173899618041 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (56601660120766486795047955233510845831004876181324270356763400417181471119043585673079792992452346201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082F04AtanP4 * (q11EdgeS005G008082F04AtanDown ^ 2)) = N3.frac (56601660120766486795047955233510845831004876181324270356763400417181471119043585673079792992452346201) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56601660120766486795047955233510845831004876181324270356763400417181471119043585673079792992452346201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (56601660120766486795047955233510845831004876181324270356763400417181471119043585673079792992452346201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082F04AtanP4 * (q11EdgeS005G008082F04AtanDown ^ 2)) = q11EdgeS005G008082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F04AtanDown ^ 2) 4 q11EdgeS005G008082F04AtanP4 q11EdgeS005G008082F04AtanP5 q11EdgeS005G008082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ff78143ce7cd7d05 : q11EdgeS005G008082F04AtanP6 = N3.frac (8005620576456226686588461918861600895565991771342747216000629348866849916540554956934087246944534511221037511248197412241) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G008082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F04AtanP6_exact : (q11EdgeS005G008082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G008082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G008082F04AtanP6 = N3.frac (8005620576456226686588461918861600895565991771342747216000629348866849916540554956934087246944534511221037511248197412241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ff78143ce7cd7d05
  have hBridge2 : q11EdgeS005G008082F04AtanP5 = N3.frac (56601660120766486795047955233510845831004876181324270356763400417181471119043585673079792992452346201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9324380de205f3ba
  have hBridge3 : q11EdgeS005G008082F04AtanDown = N3.frac (-11892767179) (274877906944) := by simp only [q11EdgeS005G008082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11892767179 : Int) * (-11892767179 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (141437911173899618041 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G008082F04AtanDown * q11EdgeS005G008082F04AtanDown) = N3.frac (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F04AtanDown ^ 2) = (q11EdgeS005G008082F04AtanDown * q11EdgeS005G008082F04AtanDown) := pow_two q11EdgeS005G008082F04AtanDown
  have hBridge10 : (q11EdgeS005G008082F04AtanDown ^ 2) = N3.frac (141437911173899618041) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56601660120766486795047955233510845831004876181324270356763400417181471119043585673079792992452346201 : Int) * (141437911173899618041 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (8005620576456226686588461918861600895565991771342747216000629348866849916540554956934087246944534511221037511248197412241 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082F04AtanP5 * (q11EdgeS005G008082F04AtanDown ^ 2)) = N3.frac (8005620576456226686588461918861600895565991771342747216000629348866849916540554956934087246944534511221037511248197412241) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8005620576456226686588461918861600895565991771342747216000629348866849916540554956934087246944534511221037511248197412241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (8005620576456226686588461918861600895565991771342747216000629348866849916540554956934087246944534511221037511248197412241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082F04AtanP5 * (q11EdgeS005G008082F04AtanDown ^ 2)) = q11EdgeS005G008082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F04AtanDown ^ 2) 5 q11EdgeS005G008082F04AtanP5 q11EdgeS005G008082F04AtanP6 q11EdgeS005G008082F04AtanP5_exact hBridge19
def q11EdgeS005G008082F04AtanSeries : QI := ⟨((-99617757947962467672319767693556275925680208848605515592657414892878266518285333070349884678838367067141027097739160932082809481015201572423326116521811 : Rat) / (45045 * 2 ^ 494)), ((-99617757945867078191024205741234128328084805172718835339662420785266922881360306720047184320771616995958036441739263359211767294238363175097616864729261 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G008082F04AtanShifted : QI := ⟨((44325795703314843506736738030208825179606629815698432991248650847667312847506291544598054679158930247505853277297357462990141999175611727087852145692448317542720902941 : Rat) / (4295825958251953125 * 2 ^ 494)), ((44325795703514675420294112097536176850044076193935361489717760539071336166464203581033589509005504815069901455197722681780717982292789130397891449527098260447691499747 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G008082F04AtanPositive : QI := ⟨((300805556519352588879887882159815556252298899153284441812090214137308480875062555873702612666908057832729900758677527753247197487409277282276055348001987377829316433693 : Rat) / (4295825958251953125 * 2 ^ 494)), ((300805556519552420794543843441588094407600283400396629499953430104777688768164614201125060543435385074968317596050510127044761002654296570963637261715336858325082663139 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G008082F04AtanValue : QI := ⟨((1505293356521 : Rat) / 1099511627776), ((1505293356523 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_dc102616380a7f98 : q11EdgeS005G008082F04AtanSeries.lo = N3.frac (-99617757947962467672319767693556275925680208848605515592657414892878266518285333070349884678838367067141027097739160932082809481015201572423326116521811) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G008082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a776c07a98e5d973 : q11EdgeS005G008082F04AtanSeries.hi = N3.frac (-99617757945867078191024205741234128328084805172718835339662420785266922881360306720047184320771616995958036441739263359211767294238363175097616864729261) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G008082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F04AtanSeries_exact : atser q11EdgeS005G008082F04AtanRatio = q11EdgeS005G008082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G008082F04AtanRatio q11EdgeS005G008082F04AtanDown q11EdgeS005G008082F04AtanUp q11EdgeS005G008082F04AtanH0 q11EdgeS005G008082F04AtanP6 q11EdgeS005G008082F04AtanSeries
    q11EdgeS005G008082F04AtanDown_exact q11EdgeS005G008082F04AtanUp_exact q11EdgeS005G008082F04AtanH0_exact q11EdgeS005G008082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082F04AtanDown = N3.frac (-11892767179) (274877906944) := by simp only [q11EdgeS005G008082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G008082F04AtanUp = N3.frac (-47571068715) (1099511627776) := by simp only [q11EdgeS005G008082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G008082F04AtanH0 = N3.frac (8527678590142998292274306653847984978580621506326504616477099456022850302472277597178623852907792337673716553025214333) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_51be968749b9c4d9
  have hBridge7 : q11EdgeS005G008082F04AtanP6 = N3.frac (8005620576456226686588461918861600895565991771342747216000629348866849916540554956934087246944534511221037511248197412241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ff78143ce7cd7d05
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-11892767179 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G008082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-11892767179 : Int) * (8527678590142998292274306653847984978580621506326504616477099456022850302472277597178623852907792337673716553025214333 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-101417696049913643007012923437864629808548633455861394960630831015707307951272525565102920758248316426833661432767282178942776607 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G008082F04AtanDown * q11EdgeS005G008082F04AtanH0) = N3.frac (-101417696049913643007012923437864629808548633455861394960630831015707307951272525565102920758248316426833661432767282178942776607) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G008082F04AtanDown) = N3.frac (11892767179) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-11892767179) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11892767179 : Int) * (8005620576456226686588461918861600895565991771342747216000629348866849916540554956934087246944534511221037511248197412241 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (95208981639205672868443179388728608174184233566809096850145908363547813528552401214271471276784428068482362128100405507212497638139 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G008082F04AtanDown) * q11EdgeS005G008082F04AtanP6) = N3.frac (95208981639205672868443179388728608174184233566809096850145908363547813528552401214271471276784428068482362128100405507212497638139) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (95208981639205672868443179388728608174184233566809096850145908363547813528552401214271471276784428068482362128100405507212497638139 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (95208981639205672868443179388728608174184233566809096850145908363547813528552401214271471276784428068482362128100405507212497638139 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G008082F04AtanDown) * q11EdgeS005G008082F04AtanP6) / (13 : Rat)) = N3.frac (95208981639205672868443179388728608174184233566809096850145908363547813528552401214271471276784428068482362128100405507212497638139) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-101417696049913643007012923437864629808548633455861394960630831015707307951272525565102920758248316426833661432767282178942776607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (95208981639205672868443179388728608174184233566809096850145908363547813528552401214271471276784428068482362128100405507212497638139 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-99617757947962467672319767693556275925680208848605515592657414892878266518285333070349884678838367067141027097739160932082809481015201572423326116521811 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G008082F04AtanDown * q11EdgeS005G008082F04AtanH0) - (((-q11EdgeS005G008082F04AtanDown) * q11EdgeS005G008082F04AtanP6) / (13 : Rat))) = N3.frac (-99617757947962467672319767693556275925680208848605515592657414892878266518285333070349884678838367067141027097739160932082809481015201572423326116521811) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-101417696049913643007012923437864629808548633455861394960630831015707307951272525565102920758248316426833661432767282178942776607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (95208981639205672868443179388728608174184233566809096850145908363547813528552401214271471276784428068482362128100405507212497638139 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-99617757947962467012521524933860962947368975684716260945560676274891225346774188110963536925970226652239731149623074417500039933279391407440717484218541 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G008082F04AtanDown * q11EdgeS005G008082F04AtanH0) + (((-q11EdgeS005G008082F04AtanDown) * q11EdgeS005G008082F04AtanP6) / (13 : Rat))) = N3.frac (-99617757947962467012521524933860962947368975684716260945560676274891225346774188110963536925970226652239731149623074417500039933279391407440717484218541) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-47571068715 : Int) * 274877906944 - (-11892767179 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G008082F04AtanUp - q11EdgeS005G008082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-99617757947962467012521524933860962947368975684716260945560676274891225346774188110963536925970226652239731149623074417500039933279391407440717484218541 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-99617757945867078191024205741234128328084805172718835339662420785266922881360306720047184320771616995958036441739263359211767294238363175097616864729261 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G008082F04AtanDown * q11EdgeS005G008082F04AtanH0) + (((-q11EdgeS005G008082F04AtanDown) * q11EdgeS005G008082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G008082F04AtanUp - q11EdgeS005G008082F04AtanDown)) = N3.frac (-99617757945867078191024205741234128328084805172718835339662420785266922881360306720047184320771616995958036441739263359211767294238363175097616864729261) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G008082F04AtanSeries.lo = N3.frac (-99617757947962467672319767693556275925680208848605515592657414892878266518285333070349884678838367067141027097739160932082809481015201572423326116521811) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dc102616380a7f98
  have hBridge53 : q11EdgeS005G008082F04AtanSeries.hi = N3.frac (-99617757945867078191024205741234128328084805172718835339662420785266922881360306720047184320771616995958036441739263359211767294238363175097616864729261) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a776c07a98e5d973
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-99617757947962467672319767693556275925680208848605515592657414892878266518285333070349884678838367067141027097739160932082809481015201572423326116521811 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-99617757947962467672319767693556275925680208848605515592657414892878266518285333070349884678838367067141027097739160932082809481015201572423326116521811 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G008082F04AtanDown * q11EdgeS005G008082F04AtanH0) - (((-q11EdgeS005G008082F04AtanDown) * q11EdgeS005G008082F04AtanP6) / (13 : Rat))) = q11EdgeS005G008082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-99617757945867078191024205741234128328084805172718835339662420785266922881360306720047184320771616995958036441739263359211767294238363175097616864729261 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-99617757945867078191024205741234128328084805172718835339662420785266922881360306720047184320771616995958036441739263359211767294238363175097616864729261 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G008082F04AtanDown * q11EdgeS005G008082F04AtanH0) + (((-q11EdgeS005G008082F04AtanDown) * q11EdgeS005G008082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G008082F04AtanUp - q11EdgeS005G008082F04AtanDown)) = q11EdgeS005G008082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_35d61624562b26f6 : q11EdgeS005G008082F04AtanShifted.lo = N3.frac (44325795703314843506736738030208825179606629815698432991248650847667312847506291544598054679158930247505853277297357462990141999175611727087852145692448317542720902941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G008082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_401d5ebad8053242 : q11EdgeS005G008082F04AtanShifted.hi = N3.frac (44325795703514675420294112097536176850044076193935361489717760539071336166464203581033589509005504815069901455197722681780717982292789130397891449527098260447691499747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G008082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F04AtanShifted_exact : atanS q11EdgeS005G008082F04AtanReduced = q11EdgeS005G008082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G008082F04AtanReduced q11EdgeS005G008082F04AtanRatio q11EdgeS005G008082F04AtanIndex q11EdgeS005G008082F04AtanSeries q11EdgeS005G008082F04AtanShifted
    q11EdgeS005G008082F04AtanIndex_exact q11EdgeS005G008082F04AtanRatio_exact q11EdgeS005G008082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G008082F04AtanSeries.lo = N3.frac (-99617757947962467672319767693556275925680208848605515592657414892878266518285333070349884678838367067141027097739160932082809481015201572423326116521811) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dc102616380a7f98
  have hBridge9 : q11EdgeS005G008082F04AtanSeries.hi = N3.frac (-99617757945867078191024205741234128328084805172718835339662420785266922881360306720047184320771616995958036441739263359211767294238363175097616864729261) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a776c07a98e5d973
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-99617757947962467672319767693556275925680208848605515592657414892878266518285333070349884678838367067141027097739160932082809481015201572423326116521811 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (44325795703314843506736738030208825179606629815698432991248650847667312847506291544598054679158930247505853277297357462990141999175611727087852145692448317542720902941 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G008082F04AtanSeries.lo) = N3.frac (44325795703314843506736738030208825179606629815698432991248650847667312847506291544598054679158930247505853277297357462990141999175611727087852145692448317542720902941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-99617757945867078191024205741234128328084805172718835339662420785266922881360306720047184320771616995958036441739263359211767294238363175097616864729261 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (44325795703514675420294112097536176850044076193935361489717760539071336166464203581033589509005504815069901455197722681780717982292789130397891449527098260447691499747 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G008082F04AtanSeries.hi) = N3.frac (44325795703514675420294112097536176850044076193935361489717760539071336166464203581033589509005504815069901455197722681780717982292789130397891449527098260447691499747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G008082F04AtanShifted.lo = N3.frac (44325795703314843506736738030208825179606629815698432991248650847667312847506291544598054679158930247505853277297357462990141999175611727087852145692448317542720902941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_35d61624562b26f6
  have hBridge21 : q11EdgeS005G008082F04AtanShifted.hi = N3.frac (44325795703514675420294112097536176850044076193935361489717760539071336166464203581033589509005504815069901455197722681780717982292789130397891449527098260447691499747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_401d5ebad8053242
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (44325795703314843506736738030208825179606629815698432991248650847667312847506291544598054679158930247505853277297357462990141999175611727087852145692448317542720902941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (44325795703314843506736738030208825179606629815698432991248650847667312847506291544598054679158930247505853277297357462990141999175611727087852145692448317542720902941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G008082F04AtanSeries.lo) = q11EdgeS005G008082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (44325795703514675420294112097536176850044076193935361489717760539071336166464203581033589509005504815069901455197722681780717982292789130397891449527098260447691499747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (44325795703514675420294112097536176850044076193935361489717760539071336166464203581033589509005504815069901455197722681780717982292789130397891449527098260447691499747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G008082F04AtanSeries.hi) = q11EdgeS005G008082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G008082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ef96083b2e16b090 : q11EdgeS005G008082F04AtanPositive.lo = N3.frac (300805556519352588879887882159815556252298899153284441812090214137308480875062555873702612666908057832729900758677527753247197487409277282276055348001987377829316433693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G008082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f3b0e4990e467341 : q11EdgeS005G008082F04AtanPositive.hi = N3.frac (300805556519552420794543843441588094407600283400396629499953430104777688768164614201125060543435385074968317596050510127044761002654296570963637261715336858325082663139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G008082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F04AtanPositive_exact : atanP q11EdgeS005G008082F04AtanMagnitude = q11EdgeS005G008082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G008082F04AtanMagnitude q11EdgeS005G008082F04AtanReduced q11EdgeS005G008082F04AtanShifted q11EdgeS005G008082F04AtanPositive
    q11EdgeS005G008082F04AtanReduced_exact q11EdgeS005G008082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082F04AtanMagnitude = N3.frac (14343837767871665642941) (2933632821575000000000) := by simp only [q11EdgeS005G008082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 2933632821575000000000 < (14343837767871665642941 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G008082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G008082F04AtanShifted.lo = N3.frac (44325795703314843506736738030208825179606629815698432991248650847667312847506291544598054679158930247505853277297357462990141999175611727087852145692448317542720902941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_35d61624562b26f6
  have hBridge24 : q11EdgeS005G008082F04AtanShifted.hi = N3.frac (44325795703514675420294112097536176850044076193935361489717760539071336166464203581033589509005504815069901455197722681780717982292789130397891449527098260447691499747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_401d5ebad8053242
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (44325795703514675420294112097536176850044076193935361489717760539071336166464203581033589509005504815069901455197722681780717982292789130397891449527098260447691499747 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (300805556519352588879887882159815556252298899153284441812090214137308480875062555873702612666908057832729900758677527753247197487409277282276055348001987377829316433693 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G008082F04AtanShifted.hi) = N3.frac (300805556519352588879887882159815556252298899153284441812090214137308480875062555873702612666908057832729900758677527753247197487409277282276055348001987377829316433693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (44325795703314843506736738030208825179606629815698432991248650847667312847506291544598054679158930247505853277297357462990141999175611727087852145692448317542720902941 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (300805556519552420794543843441588094407600283400396629499953430104777688768164614201125060543435385074968317596050510127044761002654296570963637261715336858325082663139 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G008082F04AtanShifted.lo) = N3.frac (300805556519552420794543843441588094407600283400396629499953430104777688768164614201125060543435385074968317596050510127044761002654296570963637261715336858325082663139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G008082F04AtanPositive.lo = N3.frac (300805556519352588879887882159815556252298899153284441812090214137308480875062555873702612666908057832729900758677527753247197487409277282276055348001987377829316433693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ef96083b2e16b090
  have hBridge46 : q11EdgeS005G008082F04AtanPositive.hi = N3.frac (300805556519552420794543843441588094407600283400396629499953430104777688768164614201125060543435385074968317596050510127044761002654296570963637261715336858325082663139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f3b0e4990e467341
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (300805556519352588879887882159815556252298899153284441812090214137308480875062555873702612666908057832729900758677527753247197487409277282276055348001987377829316433693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (300805556519352588879887882159815556252298899153284441812090214137308480875062555873702612666908057832729900758677527753247197487409277282276055348001987377829316433693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G008082F04AtanShifted.hi) = q11EdgeS005G008082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (300805556519552420794543843441588094407600283400396629499953430104777688768164614201125060543435385074968317596050510127044761002654296570963637261715336858325082663139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (300805556519552420794543843441588094407600283400396629499953430104777688768164614201125060543435385074968317596050510127044761002654296570963637261715336858325082663139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G008082F04AtanShifted.lo) = q11EdgeS005G008082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G008082F04AtanValue_exact : atanI q11EdgeS005G008082F04AtanArgument = q11EdgeS005G008082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G008082F04AtanArgument q11EdgeS005G008082F04AtanMagnitude q11EdgeS005G008082F04AtanPositive q11EdgeS005G008082F04AtanValue
    q11EdgeS005G008082F04AtanMagnitude_exact q11EdgeS005G008082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082F04AtanArgument = N3.frac (14343837767871665642941) (2933632821575000000000) := by simp only [q11EdgeS005G008082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 2933632821575000000000 ≤ (14343837767871665642941 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G008082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082F04AtanPositive.lo = N3.frac (300805556519352588879887882159815556252298899153284441812090214137308480875062555873702612666908057832729900758677527753247197487409277282276055348001987377829316433693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ef96083b2e16b090
  have hBridge10 : q11EdgeS005G008082F04AtanPositive.hi = N3.frac (300805556519552420794543843441588094407600283400396629499953430104777688768164614201125060543435385074968317596050510127044761002654296570963637261715336858325082663139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f3b0e4990e467341
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1505293356521 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (300805556519352588879887882159815556252298899153284441812090214137308480875062555873702612666908057832729900758677527753247197487409277282276055348001987377829316433693 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8857730480762536148376779511280631489938312980074214323833433902485377075959504715487366820799223816978513857429271290295809259208719547282401992117645503177601056768 rfl
  have hInt13 : (300805556519352588879887882159815556252298899153284441812090214137308480875062555873702612666908057832729900758677527753247197487409277282276055348001987377829316433693 : Int) * 1099511627776 < ((1505293356521 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 210859712408274760824410794263771206388882942232962700504995824294897232260191030219386365073724207184418992568139105785212712716531187970876724535882354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS005G008082F04AtanPositive.lo) = N3.frac (1505293356521) 1099511627776 := root129_rdn_cert (1505293356521 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1505293356523 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (300805556519552420794543843441588094407600283400396629499953430104777688768164614201125060543435385074968317596050510127044761002654296570963637261715336858325082663139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8857801356695939119344031446722071019482769737947687121307609407094321420160612903689873186466551556754728889776445564587036864869664693425339425181535917718963748863 rfl
  have hInt17 : (300805556519552420794543843441588094407600283400396629499953430104777688768164614201125060543435385074968317596050510127044761002654296570963637261715336858325082663139 : Int) * 1099511627776 ≤ (1505293356523 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 210859641532341357853443542328329766859338485475089227707521648790288287915989922031183858708056879444642777535791931510921485110870242824733787102818464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS005G008082F04AtanPositive.hi) = N3.frac (1505293356523) 1099511627776 := root129_rup_cert (1505293356523 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G008082F04AtanValue.lo = N3.frac (1505293356521) (1099511627776) := by simp only [q11EdgeS005G008082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G008082F04AtanValue.hi = N3.frac (1505293356523) (1099511627776) := by simp only [q11EdgeS005G008082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1505293356521 : Int) * 1099511627776 = (1505293356521 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G008082F04AtanPositive.lo) = q11EdgeS005G008082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1505293356523 : Int) * 1099511627776 = (1505293356523 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G008082F04AtanPositive.hi) = q11EdgeS005G008082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G008082F04 : EV := ⟨⟨((196662352263 : Rat) / 34359738368), ((6293195272425 : Rat) / 1099511627776)⟩, ⟨((958043719749 : Rat) / 549755813888), ((1916087439499 : Rat) / 1099511627776)⟩, ⟨((1505293356521 : Rat) / 1099511627776), ((1505293356523 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G008082F04AtU_exact : edge q11EdgeS005G008082F04U q11EdgeS005G008082Y = q11EdgeS005G008082F04 := by
  refine q11Edge082_exact q11EdgeS005G008082F04U q11EdgeS005G008082Y q11EdgeS005G008082F04LogArgument q11EdgeS005G008082F04AtanArgument q11EdgeS005G008082F04LogValue q11EdgeS005G008082F04AtanValue q11EdgeS005G008082F04
    q11EdgeS005G008082F04LogArgument_exact q11EdgeS005G008082F04AtanArgument_exact q11EdgeS005G008082F04LogValue_exact q11EdgeS005G008082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082F04U = N3.frac (14343837767871665642941) (2562896631539764045000) := by simp only [q11EdgeS005G008082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 2562896631539764045000 ≤ (14343837767871665642941 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G008082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (512579326307952809 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 512579326307952809 ≤ (586726564315000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G008082F04LogValue.lo = N3.frac (958043719749) (274877906944) := by simp only [q11EdgeS005G008082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G008082F04LogValue.hi = N3.frac (1916087439499) (549755813888) := by simp only [q11EdgeS005G008082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (958043719749 : Int) * (549755813888 : Int) = (958043719749 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F04LogValue.lo) = N3.frac (958043719749) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1916087439499 : Int) * (1099511627776 : Int) = (1916087439499 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F04LogValue.hi) = N3.frac (1916087439499) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G008082F04AtanValue.lo = N3.frac (1505293356521) (1099511627776) := by simp only [q11EdgeS005G008082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G008082F04AtanValue.hi = N3.frac (1505293356523) (1099511627776) := by simp only [q11EdgeS005G008082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((958043719749 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (408287905861 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F04LogValue.lo) - (1 : Rat)) = N3.frac (408287905861) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1408967323582956633194454056960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (14343837767871665642941 : Int) * (408287905861 : Int) * (1408967323582956633194454056960000 : Int) = (5856415484254242992354363047177201 : Int) * 2562896631539764045000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F04LogValue.lo) - (1 : Rat))) = N3.frac (5856415484254242992354363047177201) (1408967323582956633194454056960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (586726564315000000 : Int) * (1505293356521 : Int) * (8806045772393478957465337856 : Int) = (13799931239965011424189296875 : Int) * 512579326307952809 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G008082Y * q11EdgeS005G008082F04AtanValue.lo) = N3.frac (13799931239965011424189296875) (8806045772393478957465337856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1408967323582956633194454056960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1408967323582956633194454056960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((5856415484254242992354363047177201 : Int) * 8806045772393478957465337856 + (13799931239965011424189296875 : Int) * 1408967323582956633194454056960000) * (1408967323582956633194454056960000 : Int) = (8064404482648644820224650547177201 : Int) * 1408967323582956633194454056960000 * 8806045772393478957465337856 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082F04AtanValue.lo)) = N3.frac (8064404482648644820224650547177201) (1408967323582956633194454056960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1916087439499 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (816575811723 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F04LogValue.hi) - (1 : Rat)) = N3.frac (816575811723) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2817934647165913266388908113920000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (14343837767871665642941 : Int) * (816575811723 : Int) * (2817934647165913266388908113920000 : Int) = (11712830968522829822476597759997343 : Int) * 2562896631539764045000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F04LogValue.hi) - (1 : Rat))) = N3.frac (11712830968522829822476597759997343) (2817934647165913266388908113920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (586726564315000000 : Int) * (1505293356523 : Int) * (8806045772393478957465337856 : Int) = (13799931239983346629324140625 : Int) * 512579326307952809 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G008082Y * q11EdgeS005G008082F04AtanValue.hi) = N3.frac (13799931239983346629324140625) (8806045772393478957465337856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2817934647165913266388908113920000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2817934647165913266388908113920000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((11712830968522829822476597759997343 : Int) * 8806045772393478957465337856 + (13799931239983346629324140625 : Int) * 2817934647165913266388908113920000) * (2817934647165913266388908113920000 : Int) = (16128808965317500743860322759997343 : Int) * 2817934647165913266388908113920000 * 8806045772393478957465337856 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082F04AtanValue.hi)) = N3.frac (16128808965317500743860322759997343) (2817934647165913266388908113920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1408967323582956633194454056960000 : Nat) := by decide +kernel
  have hInt79 : (6293195272416 : Int) * 1408967323582956633194454056960000 ≤ (8064404482648644820224650547177201 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (8064404482648644820224650547177201 : Int) * 1099511627776 < ((6293195272416 : Int)+1) * 1408967323582956633194454056960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082F04AtanValue.lo))) = N3.frac (6293195272416) 1099511627776 := root129_rdn_cert (6293195272416 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2817934647165913266388908113920000 : Nat) := by decide +kernel
  have hInt83 : ((6293195272425 : Int)-1) * 2817934647165913266388908113920000 < (16128808965317500743860322759997343 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (16128808965317500743860322759997343 : Int) * 1099511627776 ≤ (6293195272425 : Int) * 2817934647165913266388908113920000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082F04AtanValue.hi))) = N3.frac (6293195272425) 1099511627776 := root129_rup_cert (6293195272425 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G008082F04.g.lo = N3.frac (196662352263) (34359738368) := by simp only [q11EdgeS005G008082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (6293195272416 : Int) * 34359738368 = (196662352263 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082F04AtanValue.lo))) = q11EdgeS005G008082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G008082F04.g.hi = N3.frac (6293195272425) (1099511627776) := by simp only [q11EdgeS005G008082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (6293195272425 : Int) * 1099511627776 = (6293195272425 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082F04AtanValue.hi))) = q11EdgeS005G008082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G008082F04.l.lo = N3.frac (958043719749) (549755813888) := by simp only [q11EdgeS005G008082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (958043719749 : Int) * 549755813888 = (958043719749 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F04LogValue.lo) = q11EdgeS005G008082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G008082F04.l.hi = N3.frac (1916087439499) (1099511627776) := by simp only [q11EdgeS005G008082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1916087439499 : Int) * 1099511627776 = (1916087439499 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F04LogValue.hi) = q11EdgeS005G008082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G008082F04.a.lo = N3.frac (1505293356521) (1099511627776) := by simp only [q11EdgeS005G008082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1505293356521 : Int) * 1099511627776 = (1505293356521 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G008082F04AtanValue.lo = q11EdgeS005G008082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G008082F04.a.hi = N3.frac (1505293356523) (1099511627776) := by simp only [q11EdgeS005G008082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1505293356523 : Int) * 1099511627776 = (1505293356523 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G008082F04AtanValue.hi = q11EdgeS005G008082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G008082F04_exact : edge (q11EdgeS005G008082X + frequencyEdge 4) q11EdgeS005G008082Y = q11EdgeS005G008082F04 := by
  rw [q11EdgeS005G008082F04U_exact]
  exact q11EdgeS005G008082F04AtU_exact

end Li2Lean.P0.Q11Data
end
