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

def q11EdgeS005G008082F02U : Rat := ((9218044504792137552941 : Rat) / 2562896631539764045000)
def q11EdgeS005G008082F02LogArgument : Rat := ((93578546024150620234707695075307355577749481 : Rat) / 6568439143957869066222210014274762025000000)
def q11EdgeS005G008082F02AtanArgument : Rat := ((9218044504792137552941 : Rat) / 2933632821575000000000)
theorem q11EdgeS005G008082F02U_exact : q11EdgeS005G008082X + frequencyEdge 2 = q11EdgeS005G008082F02U := by
  have hBridge1 : q11EdgeS005G008082X = N3.frac (2810802925942727440441) (2562896631539764045000) := by simp only [q11EdgeS005G008082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((2810802925942727440441 : Int) * 2 + (5 : Int) * 2562896631539764045000) * (2562896631539764045000 : Int) = (9218044504792137552941 : Int) * 2562896631539764045000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G008082X + frequencyEdge 2) = N3.frac (9218044504792137552941) (2562896631539764045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G008082F02U = N3.frac (9218044504792137552941) (2562896631539764045000) := by simp only [q11EdgeS005G008082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9218044504792137552941 : Int) * 2562896631539764045000 = (9218044504792137552941 : Int) * 2562896631539764045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G008082X + frequencyEdge 2) = q11EdgeS005G008082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G008082F02LogArgument_exact : q11EdgeS005G008082F02U ^ 2 + q11EdgeS005G008082Y ^ 2 = q11EdgeS005G008082F02LogArgument := by
  have hBridge1 : q11EdgeS005G008082F02U = N3.frac (9218044504792137552941) (2562896631539764045000) := by simp only [q11EdgeS005G008082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9218044504792137552941 : Int) * (9218044504792137552941 : Int) * (6568439143957869066222210014274762025000000 : Int) = (84972344492328524449227070075307355577749481 : Int) * 2562896631539764045000 * 2562896631539764045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082F02U * q11EdgeS005G008082F02U) = N3.frac (84972344492328524449227070075307355577749481) (6568439143957869066222210014274762025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F02U ^ 2) = (q11EdgeS005G008082F02U * q11EdgeS005G008082F02U) := pow_two q11EdgeS005G008082F02U
  have hBridge8 : (q11EdgeS005G008082F02U ^ 2) = N3.frac (84972344492328524449227070075307355577749481) (6568439143957869066222210014274762025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((84972344492328524449227070075307355577749481 : Int) * 262737565758314762648888400570990481 + (344248061272883831419225000000000000 : Int) * 6568439143957869066222210014274762025000000) * (6568439143957869066222210014274762025000000 : Int) = (93578546024150620234707695075307355577749481 : Int) * 6568439143957869066222210014274762025000000 * 262737565758314762648888400570990481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G008082F02U ^ 2) + (q11EdgeS005G008082Y ^ 2)) = N3.frac (93578546024150620234707695075307355577749481) (6568439143957869066222210014274762025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G008082F02LogArgument = N3.frac (93578546024150620234707695075307355577749481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (93578546024150620234707695075307355577749481 : Int) * 6568439143957869066222210014274762025000000 = (93578546024150620234707695075307355577749481 : Int) * 6568439143957869066222210014274762025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G008082F02U ^ 2) + (q11EdgeS005G008082Y ^ 2)) = q11EdgeS005G008082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G008082F02AtanArgument_exact : q11EdgeS005G008082F02U / q11EdgeS005G008082Y = q11EdgeS005G008082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G008082F02U = N3.frac (9218044504792137552941) (2562896631539764045000) := by simp only [q11EdgeS005G008082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082Y = N3.frac (586726564315000000) (512579326307952809) := by simp only [q11EdgeS005G008082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (586726564315000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (9218044504792137552941 : Int) * 512579326307952809 * (2933632821575000000000 : Int) = (9218044504792137552941 : Int) * 2562896631539764045000 * (586726564315000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082F02U / q11EdgeS005G008082Y) = N3.frac (9218044504792137552941) (2933632821575000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G008082F02AtanArgument = N3.frac (9218044504792137552941) (2933632821575000000000) := by simp only [q11EdgeS005G008082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (9218044504792137552941 : Int) * 2933632821575000000000 = (9218044504792137552941 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G008082F02U / q11EdgeS005G008082Y) = q11EdgeS005G008082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G008082F02LogK : Int := 4
def q11EdgeS005G008082F02LogDown : Rat := ((244756348333 : Rat) / 274877906944)
def q11EdgeS005G008082F02LogUp : Rat := ((979025393333 : Rat) / 1099511627776)
def q11EdgeS005G008082F02LogY : Rat := ((-30121558611 : Rat) / 519634255277)
theorem q11EdgeS005G008082F02LogK_exact : logRed q11EdgeS005G008082F02LogArgument = q11EdgeS005G008082F02LogK := by
  have hBridge1 : q11EdgeS005G008082F02LogArgument = N3.frac (93578546024150620234707695075307355577749481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (6568439143957869066222210014274762025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (1995099392278902914319273452803317416488921 : Int) * 93578546024150620234707695075307355577749481 + (-28423571599177437787243858559099668086923758 : Int) * 6568439143957869066222210014274762025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G008082F02LogArgument.num = (93578546024150620234707695075307355577749481 : Int) ∧ q11EdgeS005G008082F02LogArgument.den = (6568439143957869066222210014274762025000000 : Nat) := N3.canonical hInt2 (1995099392278902914319273452803317416488921) (-28423571599177437787243858559099668086923758) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 93578546024150620234707695075307355577749481 := by decide +kernel
  have hInt6 : (93578546024150620234707695075307355577749481 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 93578546024150620234707695075307355577749481 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6568439143957869066222210014274762025000000 := by decide +kernel
  have hInt9 : (6568439143957869066222210014274762025000000 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 6568439143957869066222210014274762025000000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (105095026303325905059555360228396192400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (93578546024150620234707695075307355577749481 : Int) * 1 * (105095026303325905059555360228396192400000000 : Int) = (93578546024150620234707695075307355577749481 : Int) * 6568439143957869066222210014274762025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082F02LogArgument / pow2z (4 : Int)) = N3.frac (93578546024150620234707695075307355577749481) (105095026303325905059555360228396192400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (105095026303325905059555360228396192400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (93578546024150620234707695075307355577749481 : Int) * 3 ≤ (4 : Int) * 105095026303325905059555360228396192400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G008082F02LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (105095026303325905059555360228396192400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 105095026303325905059555360228396192400000000 ≤ (93578546024150620234707695075307355577749481 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G008082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 142 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G008082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G008082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 93578546024150620234707695075307355577749481 : Int) - (Nat.log2 6568439143957869066222210014274762025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G008082F02LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G008082F02LogDown_exact : rdn (q11EdgeS005G008082F02LogArgument / pow2z q11EdgeS005G008082F02LogK) = q11EdgeS005G008082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G008082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G008082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G008082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F02LogArgument = N3.frac (93578546024150620234707695075307355577749481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (105095026303325905059555360228396192400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (93578546024150620234707695075307355577749481 : Int) * 1 * (105095026303325905059555360228396192400000000 : Int) = (93578546024150620234707695075307355577749481 : Int) * 6568439143957869066222210014274762025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082F02LogArgument / pow2z q11EdgeS005G008082F02LogK) = N3.frac (93578546024150620234707695075307355577749481) (105095026303325905059555360228396192400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (105095026303325905059555360228396192400000000 : Nat) := by decide +kernel
  have hInt17 : (979025393332 : Int) * 105095026303325905059555360228396192400000000 ≤ (93578546024150620234707695075307355577749481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (93578546024150620234707695075307355577749481 : Int) * 1099511627776 < ((979025393332 : Int)+1) * 105095026303325905059555360228396192400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G008082F02LogArgument / pow2z q11EdgeS005G008082F02LogK)) = N3.frac (979025393332) 1099511627776 := root129_rdn_cert (979025393332 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G008082F02LogDown = N3.frac (244756348333) (274877906944) := by simp only [q11EdgeS005G008082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (979025393332 : Int) * 274877906944 = (244756348333 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G008082F02LogArgument / pow2z q11EdgeS005G008082F02LogK)) = q11EdgeS005G008082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G008082F02LogUp_exact : rup (q11EdgeS005G008082F02LogArgument / pow2z q11EdgeS005G008082F02LogK) = q11EdgeS005G008082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G008082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G008082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G008082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F02LogArgument = N3.frac (93578546024150620234707695075307355577749481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (105095026303325905059555360228396192400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (93578546024150620234707695075307355577749481 : Int) * 1 * (105095026303325905059555360228396192400000000 : Int) = (93578546024150620234707695075307355577749481 : Int) * 6568439143957869066222210014274762025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082F02LogArgument / pow2z q11EdgeS005G008082F02LogK) = N3.frac (93578546024150620234707695075307355577749481) (105095026303325905059555360228396192400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (105095026303325905059555360228396192400000000 : Nat) := by decide +kernel
  have hInt17 : ((979025393333 : Int)-1) * 105095026303325905059555360228396192400000000 < (93578546024150620234707695075307355577749481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (93578546024150620234707695075307355577749481 : Int) * 1099511627776 ≤ (979025393333 : Int) * 105095026303325905059555360228396192400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G008082F02LogArgument / pow2z q11EdgeS005G008082F02LogK)) = N3.frac (979025393333) 1099511627776 := root129_rup_cert (979025393333 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G008082F02LogUp = N3.frac (979025393333) (1099511627776) := by simp only [q11EdgeS005G008082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (979025393333 : Int) * 1099511627776 = (979025393333 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G008082F02LogArgument / pow2z q11EdgeS005G008082F02LogK)) = q11EdgeS005G008082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G008082F02LogY_exact : logCoordinate q11EdgeS005G008082F02LogDown = q11EdgeS005G008082F02LogY := by
  have hBridge1 : q11EdgeS005G008082F02LogDown = N3.frac (244756348333) (274877906944) := by simp only [q11EdgeS005G008082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((244756348333 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-30121558611 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G008082F02LogDown - (1 : Rat)) = N3.frac (-30121558611) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((244756348333 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (519634255277 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G008082F02LogDown + (1 : Rat)) = N3.frac (519634255277) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (519634255277 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (519634255277 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-30121558611 : Int) * 274877906944 * (519634255277 : Int) = (-30121558611 : Int) * 274877906944 * (519634255277 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G008082F02LogDown - (1 : Rat)) / (q11EdgeS005G008082F02LogDown + (1 : Rat))) = N3.frac (-30121558611) (519634255277) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G008082F02LogDown = ((q11EdgeS005G008082F02LogDown - (1 : Rat)) / (q11EdgeS005G008082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G008082F02LogDown = N3.frac (-30121558611) (519634255277) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G008082F02LogY = N3.frac (-30121558611) (519634255277) := by simp only [q11EdgeS005G008082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (519634255277 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (519634255277 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-30121558611 : Int) * 519634255277 = (-30121558611 : Int) * 519634255277 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G008082F02LogDown = q11EdgeS005G008082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G008082F02LogH0 : Rat := ((553255321830302881737821456713359742361332161696444718162541354658004601112840688432537837168488078402445838865254790508 : Rat) / 552635091018043537875521907989722823553922430336016637016177531975351486832827753767859509687781545285749233058276489865)
def q11EdgeS005G008082F02LogH1 : Rat := ((2050783014785358737293298862855656762322273362874357420516750006211781577327332169716471551501249 : Rat) / 6139940564403036723511857099668500483595200092521954037435393350458600839028710246600495630915555)
def q11EdgeS005G008082F02LogH2 : Rat := ((1519571688236791650923282459196565073926724804992326002202573419631333728 : Rat) / 7579618841341568995318337419962973940360582509994267765742774723053718265)
def q11EdgeS005G008082F02LogH3 : Rat := ((804119172280288591528749153593552593422541634215 : Rat) / 5614121619980777412694095109732313091567948956957)
def q11EdgeS005G008082F02LogH4 : Rat := ((2978383126468509600057908 : Rat) / 26731956166470957832326171)
def q11EdgeS005G008082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G008082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G008082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G008082F02LogP1 : Rat := ((907308293155908249321 : Rat) / 270019759257282402346729)
def q11EdgeS005G008082F02LogP2 : Rat := ((823208338829487544136417220312339096961041 : Rat) / 72910670389360745619403832593926144046336999441)
def q11EdgeS005G008082F02LogP3 : Rat := ((746903752815092932668528856635277840521017546634710973651703161 : Rat) / 19687321665822257130696980311592140104832681844140955235695518761178489)
def q11EdgeS005G008082F02LogP4 : Rat := ((677671969118404369888532916293265723894426623584244788253635034542478571241471803681 : Rat) / 5315965856626005821222387099280086998783723023828531634143197706024762631193688525195234312481)
def q11EdgeS005G008082F02LogP5 : Rat := ((614857397620422834046470601626632106234427227692210493636664709330274851612167869255854472996288913550601 : Rat) / 1435415820826087111364991968804474866373824494379263992249811771364549316448903256539894830357874143599348657294224649)
def q11EdgeS005G008082F02LogP6 : Rat := ((557865215969269443941991639568501145505054652362482271066837608727310454326210813982582649107924579403218836275688316057391921 : Rat) / 387590634373554453472418900865954812021013956201479079567934374328987488924478644602108336029797188025705090913648823935031090017296116323121)
theorem q11EdgeS005G008082F02LogH6_exact : hsum (q11EdgeS005G008082F02LogY ^ 2) 6 0 = q11EdgeS005G008082F02LogH6 := by
  have hBridge1 : q11EdgeS005G008082F02LogY = N3.frac (-30121558611) (519634255277) := by simp only [q11EdgeS005G008082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (519634255277 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (519634255277 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (270019759257282402346729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-30121558611 : Int) * (-30121558611 : Int) * (270019759257282402346729 : Int) = (907308293155908249321 : Int) * 519634255277 * 519634255277 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogY) = N3.frac (907308293155908249321) (270019759257282402346729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F02LogY ^ 2) = (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogY) := pow_two q11EdgeS005G008082F02LogY
  have hBridge8 : (q11EdgeS005G008082F02LogY ^ 2) = N3.frac (907308293155908249321) (270019759257282402346729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G008082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G008082F02LogH5_exact : hsum (q11EdgeS005G008082F02LogY ^ 2) 5 1 = q11EdgeS005G008082F02LogH5 := by
  have hBridge1 : q11EdgeS005G008082F02LogY = N3.frac (-30121558611) (519634255277) := by simp only [q11EdgeS005G008082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (519634255277 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (519634255277 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (270019759257282402346729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-30121558611 : Int) * (-30121558611 : Int) * (270019759257282402346729 : Int) = (907308293155908249321 : Int) * 519634255277 * 519634255277 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogY) = N3.frac (907308293155908249321) (270019759257282402346729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F02LogY ^ 2) = (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogY) := pow_two q11EdgeS005G008082F02LogY
  have hBridge8 : (q11EdgeS005G008082F02LogY ^ 2) = N3.frac (907308293155908249321) (270019759257282402346729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (270019759257282402346729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (907308293155908249321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 270019759257282402346729 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082F02LogY ^ 2) * q11EdgeS005G008082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G008082F02LogY ^ 2) * q11EdgeS005G008082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G008082F02LogY ^ 2) * q11EdgeS005G008082F02LogH6)) = q11EdgeS005G008082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082F02LogY ^ 2) 5 0 q11EdgeS005G008082F02LogH6 q11EdgeS005G008082F02LogH5 q11EdgeS005G008082F02LogH6_exact hBridge32
theorem q11EdgeS005G008082F02LogH4_exact : hsum (q11EdgeS005G008082F02LogY ^ 2) 4 2 = q11EdgeS005G008082F02LogH4 := by
  have hBridge1 : q11EdgeS005G008082F02LogY = N3.frac (-30121558611) (519634255277) := by simp only [q11EdgeS005G008082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (519634255277 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (519634255277 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (270019759257282402346729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-30121558611 : Int) * (-30121558611 : Int) * (270019759257282402346729 : Int) = (907308293155908249321 : Int) * 519634255277 * 519634255277 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogY) = N3.frac (907308293155908249321) (270019759257282402346729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F02LogY ^ 2) = (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogY) := pow_two q11EdgeS005G008082F02LogY
  have hBridge8 : (q11EdgeS005G008082F02LogY ^ 2) = N3.frac (907308293155908249321) (270019759257282402346729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F02LogH4 = N3.frac (2978383126468509600057908) (26731956166470957832326171) := by simp only [q11EdgeS005G008082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (270019759257282402346729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2970217351830106425814019 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (907308293155908249321 : Int) * (1 : Int) * (2970217351830106425814019 : Int) = (907308293155908249321 : Int) * 270019759257282402346729 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082F02LogY ^ 2) * q11EdgeS005G008082F02LogH5) = N3.frac (907308293155908249321) (2970217351830106425814019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2970217351830106425814019 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (26731956166470957832326171 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2970217351830106425814019 + (907308293155908249321 : Int) * 9) * (26731956166470957832326171 : Int) = (2978383126468509600057908 : Int) * 9 * 2970217351830106425814019 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G008082F02LogY ^ 2) * q11EdgeS005G008082F02LogH5)) = N3.frac (2978383126468509600057908) (26731956166470957832326171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26731956166470957832326171 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (26731956166470957832326171 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2978383126468509600057908 : Int) * 26731956166470957832326171 = (2978383126468509600057908 : Int) * 26731956166470957832326171 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G008082F02LogY ^ 2) * q11EdgeS005G008082F02LogH5)) = q11EdgeS005G008082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082F02LogY ^ 2) 4 1 q11EdgeS005G008082F02LogH5 q11EdgeS005G008082F02LogH4 q11EdgeS005G008082F02LogH5_exact hBridge32
theorem q11EdgeS005G008082F02LogH3_exact : hsum (q11EdgeS005G008082F02LogY ^ 2) 3 3 = q11EdgeS005G008082F02LogH3 := by
  have hBridge1 : q11EdgeS005G008082F02LogY = N3.frac (-30121558611) (519634255277) := by simp only [q11EdgeS005G008082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (519634255277 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (519634255277 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (270019759257282402346729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-30121558611 : Int) * (-30121558611 : Int) * (270019759257282402346729 : Int) = (907308293155908249321 : Int) * 519634255277 * 519634255277 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogY) = N3.frac (907308293155908249321) (270019759257282402346729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F02LogY ^ 2) = (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogY) := pow_two q11EdgeS005G008082F02LogY
  have hBridge8 : (q11EdgeS005G008082F02LogY ^ 2) = N3.frac (907308293155908249321) (270019759257282402346729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F02LogH3 = N3.frac (804119172280288591528749153593552593422541634215) (5614121619980777412694095109732313091567948956957) := by simp only [q11EdgeS005G008082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082F02LogH4 = N3.frac (2978383126468509600057908) (26731956166470957832326171) := by simp only [q11EdgeS005G008082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (270019759257282402346729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (26731956166470957832326171 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (802017374282968201813442158533187584509706993851 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (907308293155908249321 : Int) * (2978383126468509600057908 : Int) * (802017374282968201813442158533187584509706993851 : Int) = (300256856760055673615285008623572701833520052 : Int) * 270019759257282402346729 * 26731956166470957832326171 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082F02LogY ^ 2) * q11EdgeS005G008082F02LogH4) = N3.frac (300256856760055673615285008623572701833520052) (802017374282968201813442158533187584509706993851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (802017374282968201813442158533187584509706993851 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5614121619980777412694095109732313091567948956957 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 802017374282968201813442158533187584509706993851 + (300256856760055673615285008623572701833520052 : Int) * 7) * (5614121619980777412694095109732313091567948956957 : Int) = (804119172280288591528749153593552593422541634215 : Int) * 7 * 802017374282968201813442158533187584509706993851 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G008082F02LogY ^ 2) * q11EdgeS005G008082F02LogH4)) = N3.frac (804119172280288591528749153593552593422541634215) (5614121619980777412694095109732313091567948956957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5614121619980777412694095109732313091567948956957 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5614121619980777412694095109732313091567948956957 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (804119172280288591528749153593552593422541634215 : Int) * 5614121619980777412694095109732313091567948956957 = (804119172280288591528749153593552593422541634215 : Int) * 5614121619980777412694095109732313091567948956957 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G008082F02LogY ^ 2) * q11EdgeS005G008082F02LogH4)) = q11EdgeS005G008082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082F02LogY ^ 2) 3 2 q11EdgeS005G008082F02LogH4 q11EdgeS005G008082F02LogH3 q11EdgeS005G008082F02LogH4_exact hBridge32
theorem q11EdgeS005G008082F02LogH2_exact : hsum (q11EdgeS005G008082F02LogY ^ 2) 2 4 = q11EdgeS005G008082F02LogH2 := by
  have hBridge1 : q11EdgeS005G008082F02LogY = N3.frac (-30121558611) (519634255277) := by simp only [q11EdgeS005G008082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (519634255277 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (519634255277 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (270019759257282402346729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-30121558611 : Int) * (-30121558611 : Int) * (270019759257282402346729 : Int) = (907308293155908249321 : Int) * 519634255277 * 519634255277 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogY) = N3.frac (907308293155908249321) (270019759257282402346729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F02LogY ^ 2) = (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogY) := pow_two q11EdgeS005G008082F02LogY
  have hBridge8 : (q11EdgeS005G008082F02LogY ^ 2) = N3.frac (907308293155908249321) (270019759257282402346729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F02LogH2 = N3.frac (1519571688236791650923282459196565073926724804992326002202573419631333728) (7579618841341568995318337419962973940360582509994267765742774723053718265) := by simp only [q11EdgeS005G008082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082F02LogH3 = N3.frac (804119172280288591528749153593552593422541634215) (5614121619980777412694095109732313091567948956957) := by simp only [q11EdgeS005G008082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (270019759257282402346729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5614121619980777412694095109732313091567948956957 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1515923768268313799063667483992594788072116501998853553148554944610743653 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (907308293155908249321 : Int) * (804119172280288591528749153593552593422541634215 : Int) * (1515923768268313799063667483992594788072116501998853553148554944610743653 : Int) = (729583993695570371922995040794057170921660598694489810803695004118015 : Int) * 270019759257282402346729 * 5614121619980777412694095109732313091567948956957 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082F02LogY ^ 2) * q11EdgeS005G008082F02LogH3) = N3.frac (729583993695570371922995040794057170921660598694489810803695004118015) (1515923768268313799063667483992594788072116501998853553148554944610743653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1515923768268313799063667483992594788072116501998853553148554944610743653 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7579618841341568995318337419962973940360582509994267765742774723053718265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1515923768268313799063667483992594788072116501998853553148554944610743653 + (729583993695570371922995040794057170921660598694489810803695004118015 : Int) * 5) * (7579618841341568995318337419962973940360582509994267765742774723053718265 : Int) = (1519571688236791650923282459196565073926724804992326002202573419631333728 : Int) * 5 * 1515923768268313799063667483992594788072116501998853553148554944610743653 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G008082F02LogY ^ 2) * q11EdgeS005G008082F02LogH3)) = N3.frac (1519571688236791650923282459196565073926724804992326002202573419631333728) (7579618841341568995318337419962973940360582509994267765742774723053718265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7579618841341568995318337419962973940360582509994267765742774723053718265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7579618841341568995318337419962973940360582509994267765742774723053718265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1519571688236791650923282459196565073926724804992326002202573419631333728 : Int) * 7579618841341568995318337419962973940360582509994267765742774723053718265 = (1519571688236791650923282459196565073926724804992326002202573419631333728 : Int) * 7579618841341568995318337419962973940360582509994267765742774723053718265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G008082F02LogY ^ 2) * q11EdgeS005G008082F02LogH3)) = q11EdgeS005G008082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082F02LogY ^ 2) 2 3 q11EdgeS005G008082F02LogH3 q11EdgeS005G008082F02LogH2 q11EdgeS005G008082F02LogH3_exact hBridge32
theorem q11EdgeS005G008082F02LogH1_exact : hsum (q11EdgeS005G008082F02LogY ^ 2) 1 5 = q11EdgeS005G008082F02LogH1 := by
  have hBridge1 : q11EdgeS005G008082F02LogY = N3.frac (-30121558611) (519634255277) := by simp only [q11EdgeS005G008082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (519634255277 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (519634255277 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (270019759257282402346729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-30121558611 : Int) * (-30121558611 : Int) * (270019759257282402346729 : Int) = (907308293155908249321 : Int) * 519634255277 * 519634255277 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogY) = N3.frac (907308293155908249321) (270019759257282402346729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F02LogY ^ 2) = (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogY) := pow_two q11EdgeS005G008082F02LogY
  have hBridge8 : (q11EdgeS005G008082F02LogY ^ 2) = N3.frac (907308293155908249321) (270019759257282402346729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F02LogH1 = N3.frac (2050783014785358737293298862855656762322273362874357420516750006211781577327332169716471551501249) (6139940564403036723511857099668500483595200092521954037435393350458600839028710246600495630915555) := by simp only [q11EdgeS005G008082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082F02LogH2 = N3.frac (1519571688236791650923282459196565073926724804992326002202573419631333728) (7579618841341568995318337419962973940360582509994267765742774723053718265) := by simp only [q11EdgeS005G008082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (270019759257282402346729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7579618841341568995318337419962973940360582509994267765742774723053718265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2046646854801012241170619033222833494531733364173984679145131116819533613009570082200165210305185 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (907308293155908249321 : Int) * (1519571688236791650923282459196565073926724804992326002202573419631333728 : Int) * (2046646854801012241170619033222833494531733364173984679145131116819533613009570082200165210305185 : Int) = (1378719994782165374226609877607755930179999566790913790539629797415988105920695838768780398688 : Int) * 270019759257282402346729 * 7579618841341568995318337419962973940360582509994267765742774723053718265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082F02LogY ^ 2) * q11EdgeS005G008082F02LogH2) = N3.frac (1378719994782165374226609877607755930179999566790913790539629797415988105920695838768780398688) (2046646854801012241170619033222833494531733364173984679145131116819533613009570082200165210305185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2046646854801012241170619033222833494531733364173984679145131116819533613009570082200165210305185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6139940564403036723511857099668500483595200092521954037435393350458600839028710246600495630915555 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2046646854801012241170619033222833494531733364173984679145131116819533613009570082200165210305185 + (1378719994782165374226609877607755930179999566790913790539629797415988105920695838768780398688 : Int) * 3) * (6139940564403036723511857099668500483595200092521954037435393350458600839028710246600495630915555 : Int) = (2050783014785358737293298862855656762322273362874357420516750006211781577327332169716471551501249 : Int) * 3 * 2046646854801012241170619033222833494531733364173984679145131116819533613009570082200165210305185 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G008082F02LogY ^ 2) * q11EdgeS005G008082F02LogH2)) = N3.frac (2050783014785358737293298862855656762322273362874357420516750006211781577327332169716471551501249) (6139940564403036723511857099668500483595200092521954037435393350458600839028710246600495630915555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6139940564403036723511857099668500483595200092521954037435393350458600839028710246600495630915555 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6139940564403036723511857099668500483595200092521954037435393350458600839028710246600495630915555 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2050783014785358737293298862855656762322273362874357420516750006211781577327332169716471551501249 : Int) * 6139940564403036723511857099668500483595200092521954037435393350458600839028710246600495630915555 = (2050783014785358737293298862855656762322273362874357420516750006211781577327332169716471551501249 : Int) * 6139940564403036723511857099668500483595200092521954037435393350458600839028710246600495630915555 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G008082F02LogY ^ 2) * q11EdgeS005G008082F02LogH2)) = q11EdgeS005G008082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082F02LogY ^ 2) 1 4 q11EdgeS005G008082F02LogH2 q11EdgeS005G008082F02LogH1 q11EdgeS005G008082F02LogH2_exact hBridge32
theorem q11EdgeS005G008082F02LogH0_exact : hsum (q11EdgeS005G008082F02LogY ^ 2) 0 6 = q11EdgeS005G008082F02LogH0 := by
  have hBridge1 : q11EdgeS005G008082F02LogY = N3.frac (-30121558611) (519634255277) := by simp only [q11EdgeS005G008082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (519634255277 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (519634255277 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (270019759257282402346729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-30121558611 : Int) * (-30121558611 : Int) * (270019759257282402346729 : Int) = (907308293155908249321 : Int) * 519634255277 * 519634255277 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogY) = N3.frac (907308293155908249321) (270019759257282402346729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F02LogY ^ 2) = (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogY) := pow_two q11EdgeS005G008082F02LogY
  have hBridge8 : (q11EdgeS005G008082F02LogY ^ 2) = N3.frac (907308293155908249321) (270019759257282402346729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082F02LogH0 = N3.frac (553255321830302881737821456713359742361332161696444718162541354658004601112840688432537837168488078402445838865254790508) (552635091018043537875521907989722823553922430336016637016177531975351486832827753767859509687781545285749233058276489865) := by simp only [q11EdgeS005G008082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082F02LogH1 = N3.frac (2050783014785358737293298862855656762322273362874357420516750006211781577327332169716471551501249) (6139940564403036723511857099668500483595200092521954037435393350458600839028710246600495630915555) := by simp only [q11EdgeS005G008082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (270019759257282402346729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6139940564403036723511857099668500483595200092521954037435393350458600839028710246600495630915555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (552635091018043537875521907989722823553922430336016637016177531975351486832827753767859509687781545285749233058276489865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (907308293155908249321 : Int) * (2050783014785358737293298862855656762322273362874357420516750006211781577327332169716471551501249 : Int) * (552635091018043537875521907989722823553922430336016637016177531975351486832827753767859509687781545285749233058276489865 : Int) = (620230812259343862299548723636918807409731360428081146363822682653114280012934664678327480706533116696605806978300643 : Int) * 270019759257282402346729 * 6139940564403036723511857099668500483595200092521954037435393350458600839028710246600495630915555 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082F02LogY ^ 2) * q11EdgeS005G008082F02LogH1) = N3.frac (620230812259343862299548723636918807409731360428081146363822682653114280012934664678327480706533116696605806978300643) (552635091018043537875521907989722823553922430336016637016177531975351486832827753767859509687781545285749233058276489865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (552635091018043537875521907989722823553922430336016637016177531975351486832827753767859509687781545285749233058276489865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (552635091018043537875521907989722823553922430336016637016177531975351486832827753767859509687781545285749233058276489865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 552635091018043537875521907989722823553922430336016637016177531975351486832827753767859509687781545285749233058276489865 + (620230812259343862299548723636918807409731360428081146363822682653114280012934664678327480706533116696605806978300643 : Int) * 1) * (552635091018043537875521907989722823553922430336016637016177531975351486832827753767859509687781545285749233058276489865 : Int) = (553255321830302881737821456713359742361332161696444718162541354658004601112840688432537837168488078402445838865254790508 : Int) * 1 * 552635091018043537875521907989722823553922430336016637016177531975351486832827753767859509687781545285749233058276489865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G008082F02LogY ^ 2) * q11EdgeS005G008082F02LogH1)) = N3.frac (553255321830302881737821456713359742361332161696444718162541354658004601112840688432537837168488078402445838865254790508) (552635091018043537875521907989722823553922430336016637016177531975351486832827753767859509687781545285749233058276489865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (552635091018043537875521907989722823553922430336016637016177531975351486832827753767859509687781545285749233058276489865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (552635091018043537875521907989722823553922430336016637016177531975351486832827753767859509687781545285749233058276489865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (553255321830302881737821456713359742361332161696444718162541354658004601112840688432537837168488078402445838865254790508 : Int) * 552635091018043537875521907989722823553922430336016637016177531975351486832827753767859509687781545285749233058276489865 = (553255321830302881737821456713359742361332161696444718162541354658004601112840688432537837168488078402445838865254790508 : Int) * 552635091018043537875521907989722823553922430336016637016177531975351486832827753767859509687781545285749233058276489865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G008082F02LogY ^ 2) * q11EdgeS005G008082F02LogH1)) = q11EdgeS005G008082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082F02LogY ^ 2) 0 5 q11EdgeS005G008082F02LogH1 q11EdgeS005G008082F02LogH0 q11EdgeS005G008082F02LogH1_exact hBridge32
theorem q11EdgeS005G008082F02LogP0_exact : (q11EdgeS005G008082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G008082F02LogP0 := by
  have hBridge1 : q11EdgeS005G008082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G008082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G008082F02LogP1_exact : (q11EdgeS005G008082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G008082F02LogP1 := by
  have hBridge1 : q11EdgeS005G008082F02LogP1 = N3.frac (907308293155908249321) (270019759257282402346729) := by simp only [q11EdgeS005G008082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082F02LogY = N3.frac (-30121558611) (519634255277) := by simp only [q11EdgeS005G008082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (519634255277 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (519634255277 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (270019759257282402346729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-30121558611 : Int) * (-30121558611 : Int) * (270019759257282402346729 : Int) = (907308293155908249321 : Int) * 519634255277 * 519634255277 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogY) = N3.frac (907308293155908249321) (270019759257282402346729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F02LogY ^ 2) = (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogY) := pow_two q11EdgeS005G008082F02LogY
  have hBridge10 : (q11EdgeS005G008082F02LogY ^ 2) = N3.frac (907308293155908249321) (270019759257282402346729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (270019759257282402346729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (270019759257282402346729 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (907308293155908249321 : Int) * (270019759257282402346729 : Int) = (907308293155908249321 : Int) * 1 * 270019759257282402346729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082F02LogP0 * (q11EdgeS005G008082F02LogY ^ 2)) = N3.frac (907308293155908249321) (270019759257282402346729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (270019759257282402346729 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (270019759257282402346729 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (907308293155908249321 : Int) * 270019759257282402346729 = (907308293155908249321 : Int) * 270019759257282402346729 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082F02LogP0 * (q11EdgeS005G008082F02LogY ^ 2)) = q11EdgeS005G008082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F02LogY ^ 2) 0 q11EdgeS005G008082F02LogP0 q11EdgeS005G008082F02LogP1 q11EdgeS005G008082F02LogP0_exact hBridge19
theorem q11EdgeS005G008082F02LogP2_exact : (q11EdgeS005G008082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G008082F02LogP2 := by
  have hBridge1 : q11EdgeS005G008082F02LogP2 = N3.frac (823208338829487544136417220312339096961041) (72910670389360745619403832593926144046336999441) := by simp only [q11EdgeS005G008082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082F02LogP1 = N3.frac (907308293155908249321) (270019759257282402346729) := by simp only [q11EdgeS005G008082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082F02LogY = N3.frac (-30121558611) (519634255277) := by simp only [q11EdgeS005G008082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (519634255277 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (519634255277 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (270019759257282402346729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-30121558611 : Int) * (-30121558611 : Int) * (270019759257282402346729 : Int) = (907308293155908249321 : Int) * 519634255277 * 519634255277 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogY) = N3.frac (907308293155908249321) (270019759257282402346729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F02LogY ^ 2) = (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogY) := pow_two q11EdgeS005G008082F02LogY
  have hBridge10 : (q11EdgeS005G008082F02LogY ^ 2) = N3.frac (907308293155908249321) (270019759257282402346729) := hBridge9.trans hBridge8
  have hInt11 : (270019759257282402346729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (270019759257282402346729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (72910670389360745619403832593926144046336999441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (907308293155908249321 : Int) * (907308293155908249321 : Int) * (72910670389360745619403832593926144046336999441 : Int) = (823208338829487544136417220312339096961041 : Int) * 270019759257282402346729 * 270019759257282402346729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082F02LogP1 * (q11EdgeS005G008082F02LogY ^ 2)) = N3.frac (823208338829487544136417220312339096961041) (72910670389360745619403832593926144046336999441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (72910670389360745619403832593926144046336999441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (72910670389360745619403832593926144046336999441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (823208338829487544136417220312339096961041 : Int) * 72910670389360745619403832593926144046336999441 = (823208338829487544136417220312339096961041 : Int) * 72910670389360745619403832593926144046336999441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082F02LogP1 * (q11EdgeS005G008082F02LogY ^ 2)) = q11EdgeS005G008082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F02LogY ^ 2) 1 q11EdgeS005G008082F02LogP1 q11EdgeS005G008082F02LogP2 q11EdgeS005G008082F02LogP1_exact hBridge19
theorem q11EdgeS005G008082F02LogP3_exact : (q11EdgeS005G008082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G008082F02LogP3 := by
  have hBridge1 : q11EdgeS005G008082F02LogP3 = N3.frac (746903752815092932668528856635277840521017546634710973651703161) (19687321665822257130696980311592140104832681844140955235695518761178489) := by simp only [q11EdgeS005G008082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082F02LogP2 = N3.frac (823208338829487544136417220312339096961041) (72910670389360745619403832593926144046336999441) := by simp only [q11EdgeS005G008082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082F02LogY = N3.frac (-30121558611) (519634255277) := by simp only [q11EdgeS005G008082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (519634255277 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (519634255277 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (270019759257282402346729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-30121558611 : Int) * (-30121558611 : Int) * (270019759257282402346729 : Int) = (907308293155908249321 : Int) * 519634255277 * 519634255277 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogY) = N3.frac (907308293155908249321) (270019759257282402346729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F02LogY ^ 2) = (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogY) := pow_two q11EdgeS005G008082F02LogY
  have hBridge10 : (q11EdgeS005G008082F02LogY ^ 2) = N3.frac (907308293155908249321) (270019759257282402346729) := hBridge9.trans hBridge8
  have hInt11 : (72910670389360745619403832593926144046336999441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (270019759257282402346729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (19687321665822257130696980311592140104832681844140955235695518761178489 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (823208338829487544136417220312339096961041 : Int) * (907308293155908249321 : Int) * (19687321665822257130696980311592140104832681844140955235695518761178489 : Int) = (746903752815092932668528856635277840521017546634710973651703161 : Int) * 72910670389360745619403832593926144046336999441 * 270019759257282402346729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082F02LogP2 * (q11EdgeS005G008082F02LogY ^ 2)) = N3.frac (746903752815092932668528856635277840521017546634710973651703161) (19687321665822257130696980311592140104832681844140955235695518761178489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19687321665822257130696980311592140104832681844140955235695518761178489 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (19687321665822257130696980311592140104832681844140955235695518761178489 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (746903752815092932668528856635277840521017546634710973651703161 : Int) * 19687321665822257130696980311592140104832681844140955235695518761178489 = (746903752815092932668528856635277840521017546634710973651703161 : Int) * 19687321665822257130696980311592140104832681844140955235695518761178489 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082F02LogP2 * (q11EdgeS005G008082F02LogY ^ 2)) = q11EdgeS005G008082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F02LogY ^ 2) 2 q11EdgeS005G008082F02LogP2 q11EdgeS005G008082F02LogP3 q11EdgeS005G008082F02LogP2_exact hBridge19
theorem q11EdgeS005G008082F02LogP4_exact : (q11EdgeS005G008082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G008082F02LogP4 := by
  have hBridge1 : q11EdgeS005G008082F02LogP4 = N3.frac (677671969118404369888532916293265723894426623584244788253635034542478571241471803681) (5315965856626005821222387099280086998783723023828531634143197706024762631193688525195234312481) := by simp only [q11EdgeS005G008082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082F02LogP3 = N3.frac (746903752815092932668528856635277840521017546634710973651703161) (19687321665822257130696980311592140104832681844140955235695518761178489) := by simp only [q11EdgeS005G008082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082F02LogY = N3.frac (-30121558611) (519634255277) := by simp only [q11EdgeS005G008082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (519634255277 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (519634255277 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (270019759257282402346729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-30121558611 : Int) * (-30121558611 : Int) * (270019759257282402346729 : Int) = (907308293155908249321 : Int) * 519634255277 * 519634255277 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogY) = N3.frac (907308293155908249321) (270019759257282402346729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F02LogY ^ 2) = (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogY) := pow_two q11EdgeS005G008082F02LogY
  have hBridge10 : (q11EdgeS005G008082F02LogY ^ 2) = N3.frac (907308293155908249321) (270019759257282402346729) := hBridge9.trans hBridge8
  have hInt11 : (19687321665822257130696980311592140104832681844140955235695518761178489 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (270019759257282402346729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5315965856626005821222387099280086998783723023828531634143197706024762631193688525195234312481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (746903752815092932668528856635277840521017546634710973651703161 : Int) * (907308293155908249321 : Int) * (5315965856626005821222387099280086998783723023828531634143197706024762631193688525195234312481 : Int) = (677671969118404369888532916293265723894426623584244788253635034542478571241471803681 : Int) * 19687321665822257130696980311592140104832681844140955235695518761178489 * 270019759257282402346729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082F02LogP3 * (q11EdgeS005G008082F02LogY ^ 2)) = N3.frac (677671969118404369888532916293265723894426623584244788253635034542478571241471803681) (5315965856626005821222387099280086998783723023828531634143197706024762631193688525195234312481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5315965856626005821222387099280086998783723023828531634143197706024762631193688525195234312481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5315965856626005821222387099280086998783723023828531634143197706024762631193688525195234312481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (677671969118404369888532916293265723894426623584244788253635034542478571241471803681 : Int) * 5315965856626005821222387099280086998783723023828531634143197706024762631193688525195234312481 = (677671969118404369888532916293265723894426623584244788253635034542478571241471803681 : Int) * 5315965856626005821222387099280086998783723023828531634143197706024762631193688525195234312481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082F02LogP3 * (q11EdgeS005G008082F02LogY ^ 2)) = q11EdgeS005G008082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F02LogY ^ 2) 3 q11EdgeS005G008082F02LogP3 q11EdgeS005G008082F02LogP4 q11EdgeS005G008082F02LogP3_exact hBridge19
theorem q11EdgeS005G008082F02LogP5_exact : (q11EdgeS005G008082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G008082F02LogP5 := by
  have hBridge1 : q11EdgeS005G008082F02LogP5 = N3.frac (614857397620422834046470601626632106234427227692210493636664709330274851612167869255854472996288913550601) (1435415820826087111364991968804474866373824494379263992249811771364549316448903256539894830357874143599348657294224649) := by simp only [q11EdgeS005G008082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082F02LogP4 = N3.frac (677671969118404369888532916293265723894426623584244788253635034542478571241471803681) (5315965856626005821222387099280086998783723023828531634143197706024762631193688525195234312481) := by simp only [q11EdgeS005G008082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082F02LogY = N3.frac (-30121558611) (519634255277) := by simp only [q11EdgeS005G008082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (519634255277 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (519634255277 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (270019759257282402346729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-30121558611 : Int) * (-30121558611 : Int) * (270019759257282402346729 : Int) = (907308293155908249321 : Int) * 519634255277 * 519634255277 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogY) = N3.frac (907308293155908249321) (270019759257282402346729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F02LogY ^ 2) = (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogY) := pow_two q11EdgeS005G008082F02LogY
  have hBridge10 : (q11EdgeS005G008082F02LogY ^ 2) = N3.frac (907308293155908249321) (270019759257282402346729) := hBridge9.trans hBridge8
  have hInt11 : (5315965856626005821222387099280086998783723023828531634143197706024762631193688525195234312481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (270019759257282402346729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1435415820826087111364991968804474866373824494379263992249811771364549316448903256539894830357874143599348657294224649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (677671969118404369888532916293265723894426623584244788253635034542478571241471803681 : Int) * (907308293155908249321 : Int) * (1435415820826087111364991968804474866373824494379263992249811771364549316448903256539894830357874143599348657294224649 : Int) = (614857397620422834046470601626632106234427227692210493636664709330274851612167869255854472996288913550601 : Int) * 5315965856626005821222387099280086998783723023828531634143197706024762631193688525195234312481 * 270019759257282402346729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082F02LogP4 * (q11EdgeS005G008082F02LogY ^ 2)) = N3.frac (614857397620422834046470601626632106234427227692210493636664709330274851612167869255854472996288913550601) (1435415820826087111364991968804474866373824494379263992249811771364549316448903256539894830357874143599348657294224649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1435415820826087111364991968804474866373824494379263992249811771364549316448903256539894830357874143599348657294224649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1435415820826087111364991968804474866373824494379263992249811771364549316448903256539894830357874143599348657294224649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (614857397620422834046470601626632106234427227692210493636664709330274851612167869255854472996288913550601 : Int) * 1435415820826087111364991968804474866373824494379263992249811771364549316448903256539894830357874143599348657294224649 = (614857397620422834046470601626632106234427227692210493636664709330274851612167869255854472996288913550601 : Int) * 1435415820826087111364991968804474866373824494379263992249811771364549316448903256539894830357874143599348657294224649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082F02LogP4 * (q11EdgeS005G008082F02LogY ^ 2)) = q11EdgeS005G008082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F02LogY ^ 2) 4 q11EdgeS005G008082F02LogP4 q11EdgeS005G008082F02LogP5 q11EdgeS005G008082F02LogP4_exact hBridge19
theorem q11EdgeS005G008082F02LogP6_exact : (q11EdgeS005G008082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G008082F02LogP6 := by
  have hBridge1 : q11EdgeS005G008082F02LogP6 = N3.frac (557865215969269443941991639568501145505054652362482271066837608727310454326210813982582649107924579403218836275688316057391921) (387590634373554453472418900865954812021013956201479079567934374328987488924478644602108336029797188025705090913648823935031090017296116323121) := by simp only [q11EdgeS005G008082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082F02LogP5 = N3.frac (614857397620422834046470601626632106234427227692210493636664709330274851612167869255854472996288913550601) (1435415820826087111364991968804474866373824494379263992249811771364549316448903256539894830357874143599348657294224649) := by simp only [q11EdgeS005G008082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082F02LogY = N3.frac (-30121558611) (519634255277) := by simp only [q11EdgeS005G008082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (519634255277 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (519634255277 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (270019759257282402346729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-30121558611 : Int) * (-30121558611 : Int) * (270019759257282402346729 : Int) = (907308293155908249321 : Int) * 519634255277 * 519634255277 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogY) = N3.frac (907308293155908249321) (270019759257282402346729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F02LogY ^ 2) = (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogY) := pow_two q11EdgeS005G008082F02LogY
  have hBridge10 : (q11EdgeS005G008082F02LogY ^ 2) = N3.frac (907308293155908249321) (270019759257282402346729) := hBridge9.trans hBridge8
  have hInt11 : (1435415820826087111364991968804474866373824494379263992249811771364549316448903256539894830357874143599348657294224649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (270019759257282402346729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (387590634373554453472418900865954812021013956201479079567934374328987488924478644602108336029797188025705090913648823935031090017296116323121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (614857397620422834046470601626632106234427227692210493636664709330274851612167869255854472996288913550601 : Int) * (907308293155908249321 : Int) * (387590634373554453472418900865954812021013956201479079567934374328987488924478644602108336029797188025705090913648823935031090017296116323121 : Int) = (557865215969269443941991639568501145505054652362482271066837608727310454326210813982582649107924579403218836275688316057391921 : Int) * 1435415820826087111364991968804474866373824494379263992249811771364549316448903256539894830357874143599348657294224649 * 270019759257282402346729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082F02LogP5 * (q11EdgeS005G008082F02LogY ^ 2)) = N3.frac (557865215969269443941991639568501145505054652362482271066837608727310454326210813982582649107924579403218836275688316057391921) (387590634373554453472418900865954812021013956201479079567934374328987488924478644602108336029797188025705090913648823935031090017296116323121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (387590634373554453472418900865954812021013956201479079567934374328987488924478644602108336029797188025705090913648823935031090017296116323121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (387590634373554453472418900865954812021013956201479079567934374328987488924478644602108336029797188025705090913648823935031090017296116323121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (557865215969269443941991639568501145505054652362482271066837608727310454326210813982582649107924579403218836275688316057391921 : Int) * 387590634373554453472418900865954812021013956201479079567934374328987488924478644602108336029797188025705090913648823935031090017296116323121 = (557865215969269443941991639568501145505054652362482271066837608727310454326210813982582649107924579403218836275688316057391921 : Int) * 387590634373554453472418900865954812021013956201479079567934374328987488924478644602108336029797188025705090913648823935031090017296116323121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082F02LogP5 * (q11EdgeS005G008082F02LogY ^ 2)) = q11EdgeS005G008082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F02LogY ^ 2) 5 q11EdgeS005G008082F02LogP5 q11EdgeS005G008082F02LogP6 q11EdgeS005G008082F02LogP5_exact hBridge19
def q11EdgeS005G008082F02LogPositive : QI := ⟨((730220008933 : Rat) / 274877906944), ((1460440017867 : Rat) / 549755813888)⟩
theorem q11EdgeS005G008082F02LogPositive_exact : logPos q11EdgeS005G008082F02LogArgument q11EdgeS005G008082F02LogK = q11EdgeS005G008082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G008082F02LogArgument q11EdgeS005G008082F02LogK q11EdgeS005G008082F02LogDown q11EdgeS005G008082F02LogUp q11EdgeS005G008082F02LogY q11EdgeS005G008082F02LogH0 q11EdgeS005G008082F02LogP6 q11EdgeS005G008082F02LogPositive
    q11EdgeS005G008082F02LogDown_exact q11EdgeS005G008082F02LogUp_exact q11EdgeS005G008082F02LogY_exact q11EdgeS005G008082F02LogH0_exact q11EdgeS005G008082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082F02LogDown = N3.frac (244756348333) (274877906944) := by simp only [q11EdgeS005G008082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G008082F02LogUp = N3.frac (979025393333) (1099511627776) := by simp only [q11EdgeS005G008082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G008082F02LogY = N3.frac (-30121558611) (519634255277) := by simp only [q11EdgeS005G008082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G008082F02LogH0 = N3.frac (553255321830302881737821456713359742361332161696444718162541354658004601112840688432537837168488078402445838865254790508) (552635091018043537875521907989722823553922430336016637016177531975351486832827753767859509687781545285749233058276489865) := by simp only [q11EdgeS005G008082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G008082F02LogP6 = N3.frac (557865215969269443941991639568501145505054652362482271066837608727310454326210813982582649107924579403218836275688316057391921) (387590634373554453472418900865954812021013956201479079567934374328987488924478644602108336029797188025705090913648823935031090017296116323121) := by simp only [q11EdgeS005G008082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (244756348333 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G008082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (519634255277 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-30121558611 : Int) * 1 < (0 : Int) * 519634255277 := by decide +kernel
  have hBridge16 : q11EdgeS005G008082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G008082F02LogY) = N3.frac (30121558611) (519634255277) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-30121558611) (519634255277))
  have hInt18 : (519634255277 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (552635091018043537875521907989722823553922430336016637016177531975351486832827753767859509687781545285749233058276489865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (287168123961098165573509169385937735587092156539881918046583443229231624580691121225178407054972730070824552881211412952156913267605 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-30121558611 : Int) * (553255321830302881737821456713359742361332161696444718162541354658004601112840688432537837168488078402445838865254790508 : Int) * (287168123961098165573509169385937735587092156539881918046583443229231624580691121225178407054972730070824552881211412952156913267605 : Int) = (-16664912603359136048147990543844864906264726248578788768454365639042423452728106621326278181745787935854035581132833903735248464388 : Int) * 519634255277 * 552635091018043537875521907989722823553922430336016637016177531975351486832827753767859509687781545285749233058276489865 := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogH0) = N3.frac (-16664912603359136048147990543844864906264726248578788768454365639042423452728106621326278181745787935854035581132833903735248464388) (287168123961098165573509169385937735587092156539881918046583443229231624580691121225178407054972730070824552881211412952156913267605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (287168123961098165573509169385937735587092156539881918046583443229231624580691121225178407054972730070824552881211412952156913267605 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (287168123961098165573509169385937735587092156539881918046583443229231624580691121225178407054972730070824552881211412952156913267605 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-16664912603359136048147990543844864906264726248578788768454365639042423452728106621326278181745787935854035581132833903735248464388 : Int) * (287168123961098165573509169385937735587092156539881918046583443229231624580691121225178407054972730070824552881211412952156913267605 : Int) = (-33329825206718272096295981087689729812529452497157577536908731278084846905456213242652556363491575871708071162265667807470496928776 : Int) * 1 * 287168123961098165573509169385937735587092156539881918046583443229231624580691121225178407054972730070824552881211412952156913267605 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogH0)) = N3.frac (-33329825206718272096295981087689729812529452497157577536908731278084846905456213242652556363491575871708071162265667807470496928776) (287168123961098165573509169385937735587092156539881918046583443229231624580691121225178407054972730070824552881211412952156913267605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (519634255277 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (387590634373554453472418900865954812021013956201479079567934374328987488924478644602108336029797188025705090913648823935031090017296116323121 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (201405370645041965853547142211259319148074114405179077277179005533652360400721746183306921176917328681086006849741486140186773092979216454749344331359517 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (30121558611 : Int) * (557865215969269443941991639568501145505054652362482271066837608727310454326210813982582649107924579403218836275688316057391921 : Int) * (201405370645041965853547142211259319148074114405179077277179005533652360400721746183306921176917328681086006849741486140186773092979216454749344331359517 : Int) = (16803769799856522730550080055334594003751142907894739345388138529698766966379997546918381598255997083061579578937358566490623188199381731 : Int) * 519634255277 * 387590634373554453472418900865954812021013956201479079567934374328987488924478644602108336029797188025705090913648823935031090017296116323121 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G008082F02LogY) * q11EdgeS005G008082F02LogP6) = N3.frac (16803769799856522730550080055334594003751142907894739345388138529698766966379997546918381598255997083061579578937358566490623188199381731) (201405370645041965853547142211259319148074114405179077277179005533652360400721746183306921176917328681086006849741486140186773092979216454749344331359517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (519634255277 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (519634255277 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (270019759257282402346729 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-30121558611 : Int) * (-30121558611 : Int) * (270019759257282402346729 : Int) = (907308293155908249321 : Int) * 519634255277 * 519634255277 := by decide +kernel
  have hBridge37 : (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogY) = N3.frac (907308293155908249321) (270019759257282402346729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G008082F02LogY ^ 2) = (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogY) := pow_two q11EdgeS005G008082F02LogY
  have hBridge39 : (q11EdgeS005G008082F02LogY ^ 2) = N3.frac (907308293155908249321) (270019759257282402346729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (270019759257282402346729 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (270019759257282402346729 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 270019759257282402346729 - (907308293155908249321 : Int) * 1) * (270019759257282402346729 : Int) = (269112450964126494097408 : Int) * 1 * 270019759257282402346729 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G008082F02LogY ^ 2)) = N3.frac (269112450964126494097408) (270019759257282402346729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (201405370645041965853547142211259319148074114405179077277179005533652360400721746183306921176917328681086006849741486140186773092979216454749344331359517 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (270019759257282402346729 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (200728617345301892465288693646587647897130445993918860166177356211270326702646064636710929092408308901990053842131412614897443644896007848446215673872384 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (269112450964126494097408 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (16803769799856522730550080055334594003751142907894739345388138529698766966379997546918381598255997083061579578937358566490623188199381731 : Int) * 270019759257282402346729 * (200728617345301892465288693646587647897130445993918860166177356211270326702646064636710929092408308901990053842131412614897443644896007848446215673872384 : Int) = (16803769799856522730550080055334594003751142907894739345388138529698766966379997546918381598255997083061579578937358566490623188199381731 : Int) * 201405370645041965853547142211259319148074114405179077277179005533652360400721746183306921176917328681086006849741486140186773092979216454749344331359517 * (269112450964126494097408 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G008082F02LogY) * q11EdgeS005G008082F02LogP6) / ((1 : Rat) - (q11EdgeS005G008082F02LogY ^ 2))) = N3.frac (16803769799856522730550080055334594003751142907894739345388138529698766966379997546918381598255997083061579578937358566490623188199381731) (200728617345301892465288693646587647897130445993918860166177356211270326702646064636710929092408308901990053842131412614897443644896007848446215673872384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (200728617345301892465288693646587647897130445993918860166177356211270326702646064636710929092408308901990053842131412614897443644896007848446215673872384 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (100364308672650946232644346823293823948565222996959430083088678105635163351323032318355464546204154450995026921065706307448721822448003924223107836936192 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (16803769799856522730550080055334594003751142907894739345388138529698766966379997546918381598255997083061579578937358566490623188199381731 : Int) * (100364308672650946232644346823293823948565222996959430083088678105635163351323032318355464546204154450995026921065706307448721822448003924223107836936192 : Int) = (16803769799856522730550080055334594003751142907894739345388138529698766966379997546918381598255997083061579578937358566490623188199381731 : Int) * 1 * 200728617345301892465288693646587647897130445993918860166177356211270326702646064636710929092408308901990053842131412614897443644896007848446215673872384 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G008082F02LogY) * q11EdgeS005G008082F02LogP6) / ((1 : Rat) - (q11EdgeS005G008082F02LogY ^ 2)))) = N3.frac (16803769799856522730550080055334594003751142907894739345388138529698766966379997546918381598255997083061579578937358566490623188199381731) (100364308672650946232644346823293823948565222996959430083088678105635163351323032318355464546204154450995026921065706307448721822448003924223107836936192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS005G008082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G008082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G008082F02LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G008082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((979025393333 : Int) * 274877906944 - (244756348333 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge71 : (q11EdgeS005G008082F02LogUp - q11EdgeS005G008082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (979025393332 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (244756348333 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 274877906944 * (979025393332 : Int) = (1 : Int) * 1099511627776 * (244756348333 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G008082F02LogUp - q11EdgeS005G008082F02LogDown) / q11EdgeS005G008082F02LogDown) = N3.frac (1) (979025393332) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (287168123961098165573509169385937735587092156539881918046583443229231624580691121225178407054972730070824552881211412952156913267605 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (100364308672650946232644346823293823948565222996959430083088678105635163351323032318355464546204154450995026921065706307448721822448003924223107836936192 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (5520036976995802042795439075281160317171087264832768654569877295809933984322766777509550550041228494804726480658613846909679700234640215832270931031490560 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-33329825206718272096295981087689729812529452497157577536908731278084846905456213242652556363491575871708071162265667807470496928776 : Int) * 100364308672650946232644346823293823948565222996959430083088678105635163351323032318355464546204154450995026921065706307448721822448003924223107836936192 - (16803769799856522730550080055334594003751142907894739345388138529698766966379997546918381598255997083061579578937358566490623188199381731 : Int) * 287168123961098165573509169385937735587092156539881918046583443229231624580691121225178407054972730070824552881211412952156913267605) * (5520036976995802042795439075281160317171087264832768654569877295809933984322766777509550550041228494804726480658613846909679700234640215832270931031490560 : Int) = (-640676496541849366281164130061445616712149211146932580343247306044459743236585425665941083275862779340064159024949945404273764896118031510608119264724677 : Int) * 287168123961098165573509169385937735587092156539881918046583443229231624580691121225178407054972730070824552881211412952156913267605 * 100364308672650946232644346823293823948565222996959430083088678105635163351323032318355464546204154450995026921065706307448721822448003924223107836936192 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G008082F02LogY) * q11EdgeS005G008082F02LogP6) / ((1 : Rat) - (q11EdgeS005G008082F02LogY ^ 2))))) = N3.frac (-640676496541849366281164130061445616712149211146932580343247306044459743236585425665941083275862779340064159024949945404273764896118031510608119264724677) (5520036976995802042795439075281160317171087264832768654569877295809933984322766777509550550041228494804726480658613846909679700234640215832270931031490560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G008082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5520036976995802042795439075281160317171087264832768654569877295809933984322766777509550550041228494804726480658613846909679700234640215832270931031490560 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (526431749057369426993888766792408019749745108111645570237148027020448110992695501090006880764124726753685615602361092272727937720741292556025593856000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-640676496541849366281164130061445616712149211146932580343247306044459743236585425665941083275862779340064159024949945404273764896118031510608119264724677 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 5520036976995802042795439075281160317171087264832768654569877295809933984322766777509550550041228494804726480658613846909679700234640215832270931031490560) * (526431749057369426993888766792408019749745108111645570237148027020448110992695501090006880764124726753685615602361092272727937720741292556025593856000000000000000000000 : Int) = (1398479058477715121959229494224836496521640427564681982442774048259534971183914324831353144241208648487076951070341106624515058193595109955340325233514256386117343364683 : Int) * 5520036976995802042795439075281160317171087264832768654569877295809933984322766777509550550041228494804726480658613846909679700234640215832270931031490560 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G008082F02LogY) * q11EdgeS005G008082F02LogP6) / ((1 : Rat) - (q11EdgeS005G008082F02LogY ^ 2))))) + ((q11EdgeS005G008082F02LogK : Rat) * L2.lo)) = N3.frac (1398479058477715121959229494224836496521640427564681982442774048259534971183914324831353144241208648487076951070341106624515058193595109955340325233514256386117343364683) (526431749057369426993888766792408019749745108111645570237148027020448110992695501090006880764124726753685615602361092272727937720741292556025593856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (287168123961098165573509169385937735587092156539881918046583443229231624580691121225178407054972730070824552881211412952156913267605 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (100364308672650946232644346823293823948565222996959430083088678105635163351323032318355464546204154450995026921065706307448721822448003924223107836936192 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (5520036976995802042795439075281160317171087264832768654569877295809933984322766777509550550041228494804726480658613846909679700234640215832270931031490560 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-33329825206718272096295981087689729812529452497157577536908731278084846905456213242652556363491575871708071162265667807470496928776 : Int) * 100364308672650946232644346823293823948565222996959430083088678105635163351323032318355464546204154450995026921065706307448721822448003924223107836936192 + (16803769799856522730550080055334594003751142907894739345388138529698766966379997546918381598255997083061579578937358566490623188199381731 : Int) * 287168123961098165573509169385937735587092156539881918046583443229231624580691121225178407054972730070824552881211412952156913267605) * (5520036976995802042795439075281160317171087264832768654569877295809933984322766777509550550041228494804726480658613846909679700234640215832270931031490560 : Int) = (-640676496541847517866486145843945256203343124341592167717527437623131750541347158801574781476132618318088350865270808630520081786675717542057417332734267 : Int) * 287168123961098165573509169385937735587092156539881918046583443229231624580691121225178407054972730070824552881211412952156913267605 * 100364308672650946232644346823293823948565222996959430083088678105635163351323032318355464546204154450995026921065706307448721822448003924223107836936192 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082F02LogY) * q11EdgeS005G008082F02LogP6) / ((1 : Rat) - (q11EdgeS005G008082F02LogY ^ 2))))) = N3.frac (-640676496541847517866486145843945256203343124341592167717527437623131750541347158801574781476132618318088350865270808630520081786675717542057417332734267) (5520036976995802042795439075281160317171087264832768654569877295809933984322766777509550550041228494804726480658613846909679700234640215832270931031490560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5520036976995802042795439075281160317171087264832768654569877295809933984322766777509550550041228494804726480658613846909679700234640215832270931031490560 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (979025393332 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (5520036976995802042795439075281160317171087264832768654569877295809933984322766777509550550041228494804726480658613846909679700234640215832270931031490560 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-640676496541847517866486145843945256203343124341592167717527437623131750541347158801574781476132618318088350865270808630520081786675717542057417332734267 : Int) * 979025393332 + (1 : Int) * 5520036976995802042795439075281160317171087264832768654569877295809933984322766777509550550041228494804726480658613846909679700234640215832270931031490560) * (5520036976995802042795439075281160317171087264832768654569877295809933984322766777509550550041228494804726480658613846909679700234640215832270931031490560 : Int) = (-640676496536209219805381731684476387785200372448385968073747298845020536400983170418566698830465360214927283208923255632217793368429021518538916892752187 : Int) * 5520036976995802042795439075281160317171087264832768654569877295809933984322766777509550550041228494804726480658613846909679700234640215832270931031490560 * 979025393332 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082F02LogY) * q11EdgeS005G008082F02LogP6) / ((1 : Rat) - (q11EdgeS005G008082F02LogY ^ 2))))) + ((q11EdgeS005G008082F02LogUp - q11EdgeS005G008082F02LogDown) / q11EdgeS005G008082F02LogDown)) = N3.frac (-640676496536209219805381731684476387785200372448385968073747298845020536400983170418566698830465360214927283208923255632217793368429021518538916892752187) (5520036976995802042795439075281160317171087264832768654569877295809933984322766777509550550041228494804726480658613846909679700234640215832270931031490560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G008082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5520036976995802042795439075281160317171087264832768654569877295809933984322766777509550550041228494804726480658613846909679700234640215832270931031490560 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (526431749057369426993888766792408019749745108111645570237148027020448110992695501090006880764124726753685615602361092272727937720741292556025593856000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-640676496536209219805381731684476387785200372448385968073747298845020536400983170418566698830465360214927283208923255632217793368429021518538916892752187 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 5520036976995802042795439075281160317171087264832768654569877295809933984322766777509550550041228494804726480658613846909679700234640215832270931031490560) * (526431749057369426993888766792408019749745108111645570237148027020448110992695501090006880764124726753685615602361092272727937720741292556025593856000000000000000000000 : Int) = (1398479058478253008244807511105344198118675892328291988158924747518222017373592685239240995992792557162764271590378910632166852384032757334233979215000677099859512146357 : Int) * 5520036976995802042795439075281160317171087264832768654569877295809933984322766777509550550041228494804726480658613846909679700234640215832270931031490560 * 125000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082F02LogY) * q11EdgeS005G008082F02LogP6) / ((1 : Rat) - (q11EdgeS005G008082F02LogY ^ 2))))) + ((q11EdgeS005G008082F02LogUp - q11EdgeS005G008082F02LogDown) / q11EdgeS005G008082F02LogDown)) + ((q11EdgeS005G008082F02LogK : Rat) * L2.hi)) = N3.frac (1398479058478253008244807511105344198118675892328291988158924747518222017373592685239240995992792557162764271590378910632166852384032757334233979215000677099859512146357) (526431749057369426993888766792408019749745108111645570237148027020448110992695501090006880764124726753685615602361092272727937720741292556025593856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (526431749057369426993888766792408019749745108111645570237148027020448110992695501090006880764124726753685615602361092272727937720741292556025593856000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2920880035732 : Int) * 526431749057369426993888766792408019749745108111645570237148027020448110992695501090006880764124726753685615602361092272727937720741292556025593856000000000000000000000 ≤ (1398479058477715121959229494224836496521640427564681982442774048259534971183914324831353144241208648487076951070341106624515058193595109955340325233514256386117343364683 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (1398479058477715121959229494224836496521640427564681982442774048259534971183914324831353144241208648487076951070341106624515058193595109955340325233514256386117343364683 : Int) * 1099511627776 < ((2920880035732 : Int)+1) * 526431749057369426993888766792408019749745108111645570237148027020448110992695501090006880764124726753685615602361092272727937720741292556025593856000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G008082F02LogY) * q11EdgeS005G008082F02LogP6) / ((1 : Rat) - (q11EdgeS005G008082F02LogY ^ 2))))) + ((q11EdgeS005G008082F02LogK : Rat) * L2.lo))) = N3.frac (2920880035732) 1099511627776 := root129_rdn_cert (2920880035732 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (526431749057369426993888766792408019749745108111645570237148027020448110992695501090006880764124726753685615602361092272727937720741292556025593856000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2920880035734 : Int)-1) * 526431749057369426993888766792408019749745108111645570237148027020448110992695501090006880764124726753685615602361092272727937720741292556025593856000000000000000000000 < (1398479058478253008244807511105344198118675892328291988158924747518222017373592685239240995992792557162764271590378910632166852384032757334233979215000677099859512146357 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (1398479058478253008244807511105344198118675892328291988158924747518222017373592685239240995992792557162764271590378910632166852384032757334233979215000677099859512146357 : Int) * 1099511627776 ≤ (2920880035734 : Int) * 526431749057369426993888766792408019749745108111645570237148027020448110992695501090006880764124726753685615602361092272727937720741292556025593856000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082F02LogY) * q11EdgeS005G008082F02LogP6) / ((1 : Rat) - (q11EdgeS005G008082F02LogY ^ 2))))) + ((q11EdgeS005G008082F02LogUp - q11EdgeS005G008082F02LogDown) / q11EdgeS005G008082F02LogDown)) + ((q11EdgeS005G008082F02LogK : Rat) * L2.hi))) = N3.frac (2920880035734) 1099511627776 := root129_rup_cert (2920880035734 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G008082F02LogPositive.lo = N3.frac (730220008933) (274877906944) := by simp only [q11EdgeS005G008082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G008082F02LogPositive.hi = N3.frac (1460440017867) (549755813888) := by simp only [q11EdgeS005G008082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2920880035732 : Int) * 274877906944 = (730220008933 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G008082F02LogY) * q11EdgeS005G008082F02LogP6) / ((1 : Rat) - (q11EdgeS005G008082F02LogY ^ 2))))) + ((q11EdgeS005G008082F02LogK : Rat) * L2.lo))) = q11EdgeS005G008082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2920880035734 : Int) * 549755813888 = (1460440017867 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G008082F02LogY * q11EdgeS005G008082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082F02LogY) * q11EdgeS005G008082F02LogP6) / ((1 : Rat) - (q11EdgeS005G008082F02LogY ^ 2))))) + ((q11EdgeS005G008082F02LogUp - q11EdgeS005G008082F02LogDown) / q11EdgeS005G008082F02LogDown)) + ((q11EdgeS005G008082F02LogK : Rat) * L2.hi))) = q11EdgeS005G008082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G008082F02LogValue : QI := ⟨((730220008933 : Rat) / 274877906944), ((1460440017867 : Rat) / 549755813888)⟩
theorem q11EdgeS005G008082F02LogValue_exact : logI q11EdgeS005G008082F02LogArgument = q11EdgeS005G008082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G008082F02LogArgument q11EdgeS005G008082F02LogK q11EdgeS005G008082F02LogPositive q11EdgeS005G008082F02LogValue q11EdgeS005G008082F02LogK_exact q11EdgeS005G008082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082F02LogArgument = N3.frac (93578546024150620234707695075307355577749481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (6568439143957869066222210014274762025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 6568439143957869066222210014274762025000000 < (93578546024150620234707695075307355577749481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G008082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082F02LogPositive.lo = N3.frac (730220008933) (274877906944) := by simp only [q11EdgeS005G008082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G008082F02LogPositive.hi = N3.frac (1460440017867) (549755813888) := by simp only [q11EdgeS005G008082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G008082F02LogValue.lo = N3.frac (730220008933) (274877906944) := by simp only [q11EdgeS005G008082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G008082F02LogValue.hi = N3.frac (1460440017867) (549755813888) := by simp only [q11EdgeS005G008082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (730220008933 : Int) * 274877906944 = (730220008933 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G008082F02LogPositive.lo = q11EdgeS005G008082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1460440017867 : Int) * 549755813888 = (1460440017867 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G008082F02LogPositive.hi = q11EdgeS005G008082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G008082F02AtanMagnitude : Rat := ((9218044504792137552941 : Rat) / 2933632821575000000000)
def q11EdgeS005G008082F02AtanReduced : Rat := ((2933632821575000000000 : Rat) / 9218044504792137552941)
def q11EdgeS005G008082F02AtanRatio : Rat := ((148028634206344849827 : Rat) / 2341518284749620600692)
def q11EdgeS005G008082F02AtanDown : Rat := ((69510114703 : Rat) / 1099511627776)
def q11EdgeS005G008082F02AtanUp : Rat := ((4344382169 : Rat) / 68719476736)
def q11EdgeS005G008082F02AtanIndex : Nat := 1
theorem q11EdgeS005G008082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G008082F02AtanArgument = q11EdgeS005G008082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G008082F02AtanArgument = N3.frac (9218044504792137552941) (2933632821575000000000) := by simp only [q11EdgeS005G008082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 2933632821575000000000 ≤ (9218044504792137552941 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G008082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G008082F02AtanMagnitude = N3.frac (9218044504792137552941) (2933632821575000000000) := by simp only [q11EdgeS005G008082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9218044504792137552941 : Int) * 2933632821575000000000 = (9218044504792137552941 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G008082F02AtanArgument = q11EdgeS005G008082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G008082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G008082F02AtanMagnitude = q11EdgeS005G008082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G008082F02AtanMagnitude = N3.frac (9218044504792137552941) (2933632821575000000000) := by simp only [q11EdgeS005G008082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 2933632821575000000000 < (9218044504792137552941 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G008082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9218044504792137552941 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9218044504792137552941 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 2933632821575000000000 * (9218044504792137552941 : Int) = (2933632821575000000000 : Int) * 1 * (9218044504792137552941 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G008082F02AtanMagnitude) = N3.frac (2933632821575000000000) (9218044504792137552941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G008082F02AtanReduced = N3.frac (2933632821575000000000) (9218044504792137552941) := by simp only [q11EdgeS005G008082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (9218044504792137552941 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9218044504792137552941 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2933632821575000000000 : Int) * 9218044504792137552941 = (2933632821575000000000 : Int) * 9218044504792137552941 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G008082F02AtanMagnitude) = q11EdgeS005G008082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G008082F02AtanIndex_exact : atIdx q11EdgeS005G008082F02AtanReduced = q11EdgeS005G008082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G008082F02AtanReduced = N3.frac (2933632821575000000000) (9218044504792137552941) := by simp only [q11EdgeS005G008082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (9218044504792137552941 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 9218044504792137552941 ≤ (2933632821575000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G008082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (9218044504792137552941 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (2933632821575000000000 : Int) * 8 < (3 : Int) * 9218044504792137552941 := by decide +kernel
  have hBridge25 : q11EdgeS005G008082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G008082F02AtanIndex]
theorem q11EdgeS005G008082F02AtanRatio_exact : (q11EdgeS005G008082F02AtanReduced - (q11EdgeS005G008082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G008082F02AtanReduced * ((q11EdgeS005G008082F02AtanIndex : Rat) / 4)) = q11EdgeS005G008082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G008082F02AtanReduced = N3.frac (2933632821575000000000) (9218044504792137552941) := by simp only [q11EdgeS005G008082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G008082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G008082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G008082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G008082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9218044504792137552941 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (36872178019168550211764 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((2933632821575000000000 : Int) * 4 - (1 : Int) * 9218044504792137552941) * (36872178019168550211764 : Int) = (2516486781507862447059 : Int) * 9218044504792137552941 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G008082F02AtanReduced - ((q11EdgeS005G008082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (2516486781507862447059) (36872178019168550211764) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9218044504792137552941 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9218044504792137552941 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2933632821575000000000 : Int) * (1 : Int) * (9218044504792137552941 : Int) = (733408205393750000000 : Int) * 9218044504792137552941 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082F02AtanReduced * ((q11EdgeS005G008082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (733408205393750000000) (9218044504792137552941) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (9218044504792137552941 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9218044504792137552941 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 9218044504792137552941 + (733408205393750000000 : Int) * 1) * (9218044504792137552941 : Int) = (9951452710185887552941 : Int) * 1 * 9218044504792137552941 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G008082F02AtanReduced * ((q11EdgeS005G008082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (9951452710185887552941) (9218044504792137552941) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (36872178019168550211764 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (9218044504792137552941 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2341518284749620600692 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9951452710185887552941 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (2516486781507862447059 : Int) * 9218044504792137552941 * (2341518284749620600692 : Int) = (148028634206344849827 : Int) * 36872178019168550211764 * (9951452710185887552941 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G008082F02AtanReduced - ((q11EdgeS005G008082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G008082F02AtanReduced * ((q11EdgeS005G008082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (148028634206344849827) (2341518284749620600692) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G008082F02AtanRatio = N3.frac (148028634206344849827) (2341518284749620600692) := by simp only [q11EdgeS005G008082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (2341518284749620600692 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (2341518284749620600692 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (148028634206344849827 : Int) * 2341518284749620600692 = (148028634206344849827 : Int) * 2341518284749620600692 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G008082F02AtanReduced - ((q11EdgeS005G008082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G008082F02AtanReduced * ((q11EdgeS005G008082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G008082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G008082F02AtanDown_exact : rdn q11EdgeS005G008082F02AtanRatio = q11EdgeS005G008082F02AtanDown := by
  have hBridge1 : q11EdgeS005G008082F02AtanRatio = N3.frac (148028634206344849827) (2341518284749620600692) := by simp only [q11EdgeS005G008082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2341518284749620600692 : Nat) := by decide +kernel
  have hInt3 : (69510114703 : Int) * 2341518284749620600692 ≤ (148028634206344849827 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (148028634206344849827 : Int) * 1099511627776 < ((69510114703 : Int)+1) * 2341518284749620600692 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G008082F02AtanRatio) = N3.frac (69510114703) 1099511627776 := root129_rdn_cert (69510114703 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G008082F02AtanDown = N3.frac (69510114703) (1099511627776) := by simp only [q11EdgeS005G008082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (69510114703 : Int) * 1099511627776 = (69510114703 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G008082F02AtanRatio) = q11EdgeS005G008082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G008082F02AtanUp_exact : rup q11EdgeS005G008082F02AtanRatio = q11EdgeS005G008082F02AtanUp := by
  have hBridge1 : q11EdgeS005G008082F02AtanRatio = N3.frac (148028634206344849827) (2341518284749620600692) := by simp only [q11EdgeS005G008082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2341518284749620600692 : Nat) := by decide +kernel
  have hInt3 : ((69510114704 : Int)-1) * 2341518284749620600692 < (148028634206344849827 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (148028634206344849827 : Int) * 1099511627776 ≤ (69510114704 : Int) * 2341518284749620600692 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G008082F02AtanRatio) = N3.frac (69510114704) 1099511627776 := root129_rup_cert (69510114704 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G008082F02AtanUp = N3.frac (4344382169) (68719476736) := by simp only [q11EdgeS005G008082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (69510114704 : Int) * 68719476736 = (4344382169 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G008082F02AtanRatio) = q11EdgeS005G008082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G008082F02AtanH0 : Rat := ((8935604320652082487114548548778097104481780715838553080952152091864073094011193745684807512049604423726198538642888812900773 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G008082F02AtanH1 : Rat := ((2461165862342547745044405942056022464868751113336585169265603109584711619028098347284219805628511163 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G008082F02AtanH2 : Rat := ((1220940416683342876879714051561055898103268070345287545452138380840286288613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G008082F02AtanH3 : Rat := ((144240367066062398127128544698342408474218890412159 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G008082F02AtanH4 : Rat := ((13254699111346702970764055 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G008082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G008082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G008082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G008082F02AtanP1 : Rat := ((4831656046024216778209 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G008082F02AtanP2 : Rat := ((23344900147082368401696898255574823897247681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G008082F02AtanP3 : Rat := ((112794527939482152817231320310033274692820535171253206096316583329 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G008082F02AtanP4 : Rat := ((544984362877246385834770934825623601528141444483787206137035000896240322524327059877761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G008082F02AtanP5 : Rat := ((2633176991884503221393391193093703717092731170231586598342498227861307313271229189052322212009042800788510049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G008082F02AtanP6 : Rat := ((12722605533090619986549363910010976787685292216773294161089664497208608176234043372754608665525672473007205411391689772172200722241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G008082F02AtanH6_exact : hsum (-q11EdgeS005G008082F02AtanDown ^ 2) 6 0 = q11EdgeS005G008082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G008082F02AtanDown = N3.frac (69510114703) (1099511627776) := by simp only [q11EdgeS005G008082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69510114703 : Int) * (69510114703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4831656046024216778209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanDown) = N3.frac (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F02AtanDown ^ 2) = (q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanDown) := pow_two q11EdgeS005G008082F02AtanDown
  have hBridge8 : (q11EdgeS005G008082F02AtanDown ^ 2) = N3.frac (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082F02AtanDown ^ 2)) = N3.frac (-4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G008082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G008082F02AtanH5_exact : hsum (-q11EdgeS005G008082F02AtanDown ^ 2) 5 1 = q11EdgeS005G008082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G008082F02AtanDown = N3.frac (69510114703) (1099511627776) := by simp only [q11EdgeS005G008082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69510114703 : Int) * (69510114703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4831656046024216778209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanDown) = N3.frac (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F02AtanDown ^ 2) = (q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanDown) := pow_two q11EdgeS005G008082F02AtanDown
  have hBridge8 : (q11EdgeS005G008082F02AtanDown ^ 2) = N3.frac (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082F02AtanDown ^ 2)) = N3.frac (-4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4831656046024216778209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G008082F02AtanDown ^ 2)) * q11EdgeS005G008082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G008082F02AtanDown ^ 2)) * q11EdgeS005G008082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G008082F02AtanDown ^ 2)) * q11EdgeS005G008082F02AtanH6)) = q11EdgeS005G008082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082F02AtanDown ^ 2) 5 0 q11EdgeS005G008082F02AtanH6 q11EdgeS005G008082F02AtanH5 q11EdgeS005G008082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ec0cc24e506e29e3 : q11EdgeS005G008082F02AtanH4 = N3.frac (13254699111346702970764055) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G008082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F02AtanH4_exact : hsum (-q11EdgeS005G008082F02AtanDown ^ 2) 4 2 = q11EdgeS005G008082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G008082F02AtanDown = N3.frac (69510114703) (1099511627776) := by simp only [q11EdgeS005G008082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69510114703 : Int) * (69510114703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4831656046024216778209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanDown) = N3.frac (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F02AtanDown ^ 2) = (q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanDown) := pow_two q11EdgeS005G008082F02AtanDown
  have hBridge8 : (q11EdgeS005G008082F02AtanDown ^ 2) = N3.frac (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082F02AtanDown ^ 2)) = N3.frac (-4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082F02AtanH4 = N3.frac (13254699111346702970764055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ec0cc24e506e29e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4831656046024216778209 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4831656046024216778209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G008082F02AtanDown ^ 2)) * q11EdgeS005G008082F02AtanH5) = N3.frac (-4831656046024216778209) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4831656046024216778209 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13254699111346702970764055 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G008082F02AtanDown ^ 2)) * q11EdgeS005G008082F02AtanH5)) = N3.frac (13254699111346702970764055) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13254699111346702970764055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13254699111346702970764055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G008082F02AtanDown ^ 2)) * q11EdgeS005G008082F02AtanH5)) = q11EdgeS005G008082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082F02AtanDown ^ 2) 4 1 q11EdgeS005G008082F02AtanH5 q11EdgeS005G008082F02AtanH4 q11EdgeS005G008082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2e3b51a47afd8008 : q11EdgeS005G008082F02AtanH3 = N3.frac (144240367066062398127128544698342408474218890412159) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G008082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F02AtanH3_exact : hsum (-q11EdgeS005G008082F02AtanDown ^ 2) 3 3 = q11EdgeS005G008082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G008082F02AtanDown = N3.frac (69510114703) (1099511627776) := by simp only [q11EdgeS005G008082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69510114703 : Int) * (69510114703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4831656046024216778209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanDown) = N3.frac (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F02AtanDown ^ 2) = (q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanDown) := pow_two q11EdgeS005G008082F02AtanDown
  have hBridge8 : (q11EdgeS005G008082F02AtanDown ^ 2) = N3.frac (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082F02AtanDown ^ 2)) = N3.frac (-4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082F02AtanH3 = N3.frac (144240367066062398127128544698342408474218890412159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2e3b51a47afd8008
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082F02AtanH4 = N3.frac (13254699111346702970764055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ec0cc24e506e29e3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4831656046024216778209 : Int) * (13254699111346702970764055 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-64042147099570110719464820081372924531204477495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082F02AtanDown ^ 2)) * q11EdgeS005G008082F02AtanH4) = N3.frac (-64042147099570110719464820081372924531204477495) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-64042147099570110719464820081372924531204477495 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144240367066062398127128544698342408474218890412159 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G008082F02AtanDown ^ 2)) * q11EdgeS005G008082F02AtanH4)) = N3.frac (144240367066062398127128544698342408474218890412159) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144240367066062398127128544698342408474218890412159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144240367066062398127128544698342408474218890412159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G008082F02AtanDown ^ 2)) * q11EdgeS005G008082F02AtanH4)) = q11EdgeS005G008082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082F02AtanDown ^ 2) 3 2 q11EdgeS005G008082F02AtanH4 q11EdgeS005G008082F02AtanH3 q11EdgeS005G008082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1cbd9dd92ed0804a : q11EdgeS005G008082F02AtanH2 = N3.frac (1220940416683342876879714051561055898103268070345287545452138380840286288613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G008082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F02AtanH2_exact : hsum (-q11EdgeS005G008082F02AtanDown ^ 2) 2 4 = q11EdgeS005G008082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G008082F02AtanDown = N3.frac (69510114703) (1099511627776) := by simp only [q11EdgeS005G008082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69510114703 : Int) * (69510114703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4831656046024216778209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanDown) = N3.frac (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F02AtanDown ^ 2) = (q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanDown) := pow_two q11EdgeS005G008082F02AtanDown
  have hBridge8 : (q11EdgeS005G008082F02AtanDown ^ 2) = N3.frac (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082F02AtanDown ^ 2)) = N3.frac (-4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082F02AtanH2 = N3.frac (1220940416683342876879714051561055898103268070345287545452138380840286288613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1cbd9dd92ed0804a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082F02AtanH3 = N3.frac (144240367066062398127128544698342408474218890412159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2e3b51a47afd8008
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4831656046024216778209 : Int) * (144240367066062398127128544698342408474218890412159 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-696919841615492704302223290757326673035654037903278505226943331099843231 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082F02AtanDown ^ 2)) * q11EdgeS005G008082F02AtanH3) = N3.frac (-696919841615492704302223290757326673035654037903278505226943331099843231) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-696919841615492704302223290757326673035654037903278505226943331099843231 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220940416683342876879714051561055898103268070345287545452138380840286288613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G008082F02AtanDown ^ 2)) * q11EdgeS005G008082F02AtanH3)) = N3.frac (1220940416683342876879714051561055898103268070345287545452138380840286288613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220940416683342876879714051561055898103268070345287545452138380840286288613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220940416683342876879714051561055898103268070345287545452138380840286288613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G008082F02AtanDown ^ 2)) * q11EdgeS005G008082F02AtanH3)) = q11EdgeS005G008082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082F02AtanDown ^ 2) 2 3 q11EdgeS005G008082F02AtanH3 q11EdgeS005G008082F02AtanH2 q11EdgeS005G008082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_06f761c3981a0dbc : q11EdgeS005G008082F02AtanH1 = N3.frac (2461165862342547745044405942056022464868751113336585169265603109584711619028098347284219805628511163) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G008082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F02AtanH1_exact : hsum (-q11EdgeS005G008082F02AtanDown ^ 2) 1 5 = q11EdgeS005G008082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G008082F02AtanDown = N3.frac (69510114703) (1099511627776) := by simp only [q11EdgeS005G008082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69510114703 : Int) * (69510114703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4831656046024216778209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanDown) = N3.frac (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F02AtanDown ^ 2) = (q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanDown) := pow_two q11EdgeS005G008082F02AtanDown
  have hBridge8 : (q11EdgeS005G008082F02AtanDown ^ 2) = N3.frac (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082F02AtanDown ^ 2)) = N3.frac (-4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082F02AtanH1 = N3.frac (2461165862342547745044405942056022464868751113336585169265603109584711619028098347284219805628511163) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_06f761c3981a0dbc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082F02AtanH2 = N3.frac (1220940416683342876879714051561055898103268070345287545452138380840286288613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1cbd9dd92ed0804a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4831656046024216778209 : Int) * (1220940416683342876879714051561055898103268070345287545452138380840286288613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-5899164146103400121844128569810227497372609985348780023229947449952164248541487992301404783234117 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082F02AtanDown ^ 2)) * q11EdgeS005G008082F02AtanH2) = N3.frac (-5899164146103400121844128569810227497372609985348780023229947449952164248541487992301404783234117) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-5899164146103400121844128569810227497372609985348780023229947449952164248541487992301404783234117 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461165862342547745044405942056022464868751113336585169265603109584711619028098347284219805628511163 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G008082F02AtanDown ^ 2)) * q11EdgeS005G008082F02AtanH2)) = N3.frac (2461165862342547745044405942056022464868751113336585169265603109584711619028098347284219805628511163) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461165862342547745044405942056022464868751113336585169265603109584711619028098347284219805628511163 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461165862342547745044405942056022464868751113336585169265603109584711619028098347284219805628511163 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G008082F02AtanDown ^ 2)) * q11EdgeS005G008082F02AtanH2)) = q11EdgeS005G008082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082F02AtanDown ^ 2) 1 4 q11EdgeS005G008082F02AtanH2 q11EdgeS005G008082F02AtanH1 q11EdgeS005G008082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6222a8457fe6db5f : q11EdgeS005G008082F02AtanH0 = N3.frac (8935604320652082487114548548778097104481780715838553080952152091864073094011193745684807512049604423726198538642888812900773) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G008082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F02AtanH0_exact : hsum (-q11EdgeS005G008082F02AtanDown ^ 2) 0 6 = q11EdgeS005G008082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G008082F02AtanDown = N3.frac (69510114703) (1099511627776) := by simp only [q11EdgeS005G008082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69510114703 : Int) * (69510114703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4831656046024216778209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanDown) = N3.frac (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082F02AtanDown ^ 2) = (q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanDown) := pow_two q11EdgeS005G008082F02AtanDown
  have hBridge8 : (q11EdgeS005G008082F02AtanDown ^ 2) = N3.frac (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082F02AtanDown ^ 2)) = N3.frac (-4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082F02AtanH0 = N3.frac (8935604320652082487114548548778097104481780715838553080952152091864073094011193745684807512049604423726198538642888812900773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6222a8457fe6db5f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082F02AtanH1 = N3.frac (2461165862342547745044405942056022464868751113336585169265603109584711619028098347284219805628511163) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_06f761c3981a0dbc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4831656046024216778209 : Int) * (2461165862342547745044405942056022464868751113336585169265603109584711619028098347284219805628511163 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-11891506919055776043211382212339040070649856314706391006082578549270916277160993706913637066073162199205952242681251647067 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082F02AtanDown ^ 2)) * q11EdgeS005G008082F02AtanH1) = N3.frac (-11891506919055776043211382212339040070649856314706391006082578549270916277160993706913637066073162199205952242681251647067) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-11891506919055776043211382212339040070649856314706391006082578549270916277160993706913637066073162199205952242681251647067 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8935604320652082487114548548778097104481780715838553080952152091864073094011193745684807512049604423726198538642888812900773 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G008082F02AtanDown ^ 2)) * q11EdgeS005G008082F02AtanH1)) = N3.frac (8935604320652082487114548548778097104481780715838553080952152091864073094011193745684807512049604423726198538642888812900773) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8935604320652082487114548548778097104481780715838553080952152091864073094011193745684807512049604423726198538642888812900773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8935604320652082487114548548778097104481780715838553080952152091864073094011193745684807512049604423726198538642888812900773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G008082F02AtanDown ^ 2)) * q11EdgeS005G008082F02AtanH1)) = q11EdgeS005G008082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082F02AtanDown ^ 2) 0 5 q11EdgeS005G008082F02AtanH1 q11EdgeS005G008082F02AtanH0 q11EdgeS005G008082F02AtanH1_exact hBridge33
theorem q11EdgeS005G008082F02AtanP0_exact : (q11EdgeS005G008082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G008082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G008082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G008082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9f386c5314ea2de4 : q11EdgeS005G008082F02AtanP1 = N3.frac (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G008082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F02AtanP1_exact : (q11EdgeS005G008082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G008082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G008082F02AtanP1 = N3.frac (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9f386c5314ea2de4
  have hBridge2 : q11EdgeS005G008082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082F02AtanDown = N3.frac (69510114703) (1099511627776) := by simp only [q11EdgeS005G008082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69510114703 : Int) * (69510114703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4831656046024216778209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanDown) = N3.frac (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F02AtanDown ^ 2) = (q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanDown) := pow_two q11EdgeS005G008082F02AtanDown
  have hBridge10 : (q11EdgeS005G008082F02AtanDown ^ 2) = N3.frac (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4831656046024216778209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4831656046024216778209 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082F02AtanP0 * (q11EdgeS005G008082F02AtanDown ^ 2)) = N3.frac (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4831656046024216778209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4831656046024216778209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082F02AtanP0 * (q11EdgeS005G008082F02AtanDown ^ 2)) = q11EdgeS005G008082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F02AtanDown ^ 2) 0 q11EdgeS005G008082F02AtanP0 q11EdgeS005G008082F02AtanP1 q11EdgeS005G008082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_38fa2ddb73044ec4 : q11EdgeS005G008082F02AtanP2 = N3.frac (23344900147082368401696898255574823897247681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G008082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F02AtanP2_exact : (q11EdgeS005G008082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G008082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G008082F02AtanP2 = N3.frac (23344900147082368401696898255574823897247681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_38fa2ddb73044ec4
  have hBridge2 : q11EdgeS005G008082F02AtanP1 = N3.frac (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9f386c5314ea2de4
  have hBridge3 : q11EdgeS005G008082F02AtanDown = N3.frac (69510114703) (1099511627776) := by simp only [q11EdgeS005G008082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69510114703 : Int) * (69510114703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4831656046024216778209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanDown) = N3.frac (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F02AtanDown ^ 2) = (q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanDown) := pow_two q11EdgeS005G008082F02AtanDown
  have hBridge10 : (q11EdgeS005G008082F02AtanDown ^ 2) = N3.frac (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4831656046024216778209 : Int) * (4831656046024216778209 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (23344900147082368401696898255574823897247681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082F02AtanP1 * (q11EdgeS005G008082F02AtanDown ^ 2)) = N3.frac (23344900147082368401696898255574823897247681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23344900147082368401696898255574823897247681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (23344900147082368401696898255574823897247681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082F02AtanP1 * (q11EdgeS005G008082F02AtanDown ^ 2)) = q11EdgeS005G008082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F02AtanDown ^ 2) 1 q11EdgeS005G008082F02AtanP1 q11EdgeS005G008082F02AtanP2 q11EdgeS005G008082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d3afeb0f9c243268 : q11EdgeS005G008082F02AtanP3 = N3.frac (112794527939482152817231320310033274692820535171253206096316583329) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G008082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F02AtanP3_exact : (q11EdgeS005G008082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G008082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G008082F02AtanP3 = N3.frac (112794527939482152817231320310033274692820535171253206096316583329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d3afeb0f9c243268
  have hBridge2 : q11EdgeS005G008082F02AtanP2 = N3.frac (23344900147082368401696898255574823897247681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_38fa2ddb73044ec4
  have hBridge3 : q11EdgeS005G008082F02AtanDown = N3.frac (69510114703) (1099511627776) := by simp only [q11EdgeS005G008082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69510114703 : Int) * (69510114703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4831656046024216778209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanDown) = N3.frac (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F02AtanDown ^ 2) = (q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanDown) := pow_two q11EdgeS005G008082F02AtanDown
  have hBridge10 : (q11EdgeS005G008082F02AtanDown ^ 2) = N3.frac (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23344900147082368401696898255574823897247681 : Int) * (4831656046024216778209 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (112794527939482152817231320310033274692820535171253206096316583329 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082F02AtanP2 * (q11EdgeS005G008082F02AtanDown ^ 2)) = N3.frac (112794527939482152817231320310033274692820535171253206096316583329) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (112794527939482152817231320310033274692820535171253206096316583329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (112794527939482152817231320310033274692820535171253206096316583329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082F02AtanP2 * (q11EdgeS005G008082F02AtanDown ^ 2)) = q11EdgeS005G008082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F02AtanDown ^ 2) 2 q11EdgeS005G008082F02AtanP2 q11EdgeS005G008082F02AtanP3 q11EdgeS005G008082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cd28eb0a66fd5ce2 : q11EdgeS005G008082F02AtanP4 = N3.frac (544984362877246385834770934825623601528141444483787206137035000896240322524327059877761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G008082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F02AtanP4_exact : (q11EdgeS005G008082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G008082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G008082F02AtanP4 = N3.frac (544984362877246385834770934825623601528141444483787206137035000896240322524327059877761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd28eb0a66fd5ce2
  have hBridge2 : q11EdgeS005G008082F02AtanP3 = N3.frac (112794527939482152817231320310033274692820535171253206096316583329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d3afeb0f9c243268
  have hBridge3 : q11EdgeS005G008082F02AtanDown = N3.frac (69510114703) (1099511627776) := by simp only [q11EdgeS005G008082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69510114703 : Int) * (69510114703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4831656046024216778209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanDown) = N3.frac (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F02AtanDown ^ 2) = (q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanDown) := pow_two q11EdgeS005G008082F02AtanDown
  have hBridge10 : (q11EdgeS005G008082F02AtanDown ^ 2) = N3.frac (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (112794527939482152817231320310033274692820535171253206096316583329 : Int) * (4831656046024216778209 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (544984362877246385834770934825623601528141444483787206137035000896240322524327059877761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082F02AtanP3 * (q11EdgeS005G008082F02AtanDown ^ 2)) = N3.frac (544984362877246385834770934825623601528141444483787206137035000896240322524327059877761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (544984362877246385834770934825623601528141444483787206137035000896240322524327059877761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (544984362877246385834770934825623601528141444483787206137035000896240322524327059877761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082F02AtanP3 * (q11EdgeS005G008082F02AtanDown ^ 2)) = q11EdgeS005G008082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F02AtanDown ^ 2) 3 q11EdgeS005G008082F02AtanP3 q11EdgeS005G008082F02AtanP4 q11EdgeS005G008082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c9ee0eb3f33bdbc6 : q11EdgeS005G008082F02AtanP5 = N3.frac (2633176991884503221393391193093703717092731170231586598342498227861307313271229189052322212009042800788510049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G008082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F02AtanP5_exact : (q11EdgeS005G008082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G008082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G008082F02AtanP5 = N3.frac (2633176991884503221393391193093703717092731170231586598342498227861307313271229189052322212009042800788510049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c9ee0eb3f33bdbc6
  have hBridge2 : q11EdgeS005G008082F02AtanP4 = N3.frac (544984362877246385834770934825623601528141444483787206137035000896240322524327059877761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd28eb0a66fd5ce2
  have hBridge3 : q11EdgeS005G008082F02AtanDown = N3.frac (69510114703) (1099511627776) := by simp only [q11EdgeS005G008082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69510114703 : Int) * (69510114703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4831656046024216778209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanDown) = N3.frac (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F02AtanDown ^ 2) = (q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanDown) := pow_two q11EdgeS005G008082F02AtanDown
  have hBridge10 : (q11EdgeS005G008082F02AtanDown ^ 2) = N3.frac (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (544984362877246385834770934825623601528141444483787206137035000896240322524327059877761 : Int) * (4831656046024216778209 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2633176991884503221393391193093703717092731170231586598342498227861307313271229189052322212009042800788510049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082F02AtanP4 * (q11EdgeS005G008082F02AtanDown ^ 2)) = N3.frac (2633176991884503221393391193093703717092731170231586598342498227861307313271229189052322212009042800788510049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2633176991884503221393391193093703717092731170231586598342498227861307313271229189052322212009042800788510049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2633176991884503221393391193093703717092731170231586598342498227861307313271229189052322212009042800788510049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082F02AtanP4 * (q11EdgeS005G008082F02AtanDown ^ 2)) = q11EdgeS005G008082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F02AtanDown ^ 2) 4 q11EdgeS005G008082F02AtanP4 q11EdgeS005G008082F02AtanP5 q11EdgeS005G008082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_94335ae9780cc610 : q11EdgeS005G008082F02AtanP6 = N3.frac (12722605533090619986549363910010976787685292216773294161089664497208608176234043372754608665525672473007205411391689772172200722241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G008082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F02AtanP6_exact : (q11EdgeS005G008082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G008082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G008082F02AtanP6 = N3.frac (12722605533090619986549363910010976787685292216773294161089664497208608176234043372754608665525672473007205411391689772172200722241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_94335ae9780cc610
  have hBridge2 : q11EdgeS005G008082F02AtanP5 = N3.frac (2633176991884503221393391193093703717092731170231586598342498227861307313271229189052322212009042800788510049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c9ee0eb3f33bdbc6
  have hBridge3 : q11EdgeS005G008082F02AtanDown = N3.frac (69510114703) (1099511627776) := by simp only [q11EdgeS005G008082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69510114703 : Int) * (69510114703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4831656046024216778209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanDown) = N3.frac (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082F02AtanDown ^ 2) = (q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanDown) := pow_two q11EdgeS005G008082F02AtanDown
  have hBridge10 : (q11EdgeS005G008082F02AtanDown ^ 2) = N3.frac (4831656046024216778209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2633176991884503221393391193093703717092731170231586598342498227861307313271229189052322212009042800788510049 : Int) * (4831656046024216778209 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (12722605533090619986549363910010976787685292216773294161089664497208608176234043372754608665525672473007205411391689772172200722241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082F02AtanP5 * (q11EdgeS005G008082F02AtanDown ^ 2)) = N3.frac (12722605533090619986549363910010976787685292216773294161089664497208608176234043372754608665525672473007205411391689772172200722241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12722605533090619986549363910010976787685292216773294161089664497208608176234043372754608665525672473007205411391689772172200722241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (12722605533090619986549363910010976787685292216773294161089664497208608176234043372754608665525672473007205411391689772172200722241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082F02AtanP5 * (q11EdgeS005G008082F02AtanDown ^ 2)) = q11EdgeS005G008082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082F02AtanDown ^ 2) 5 q11EdgeS005G008082F02AtanP5 q11EdgeS005G008082F02AtanP6 q11EdgeS005G008082F02AtanP5_exact hBridge19
def q11EdgeS005G008082F02AtanSeries : QI := ⟨((9761463619870928898066982356856013356210386602458832851040605809776041065278018024496873825443230450410495380292387099957116205238138568855939356590284015009977 : Rat) / (45045 * 2 ^ 520)), ((9761463620011554190059871815148196897350495495603634306827668623381278344128321868959251275454663995416335925224361356357280041404770370963967916817583597289287 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G008082F02AtanShifted : QI := ⟨((4543133160892988647249848148131515909546706252546722593878164403193915139479622777272712269279778952416250567365709869088781322013919117087943139046266746756520914240278284649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4543133160906399720200412939705304252571100155767797920154844827569467552563316992187166752570220557209198455162642993328618601191895826201856743799450761887503064995623941783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G008082F02AtanPositive : QI := ⟨((18618239817554097209772555688160094204358332658164128637732937499103149601621384660421439195129666794277478370835210101081610614267836269205247028179164182255981854736522070377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18618239817567508282796845419700223402650098626332003565915417243960706941426216305173838851849632681732784709286553401700878738789075950018465728592902901152007597254499448471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G008082F02AtanValue : QI := ⟨((694167101983 : Rat) / 549755813888), ((21692721937 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_a69aee0b1dfc6793 : q11EdgeS005G008082F02AtanSeries.lo = N3.frac (9761463619870928898066982356856013356210386602458832851040605809776041065278018024496873825443230450410495380292387099957116205238138568855939356590284015009977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_44a19bc286aab357 : q11EdgeS005G008082F02AtanSeries.hi = N3.frac (9761463620011554190059871815148196897350495495603634306827668623381278344128321868959251275454663995416335925224361356357280041404770370963967916817583597289287) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F02AtanSeries_exact : atser q11EdgeS005G008082F02AtanRatio = q11EdgeS005G008082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G008082F02AtanRatio q11EdgeS005G008082F02AtanDown q11EdgeS005G008082F02AtanUp q11EdgeS005G008082F02AtanH0 q11EdgeS005G008082F02AtanP6 q11EdgeS005G008082F02AtanSeries
    q11EdgeS005G008082F02AtanDown_exact q11EdgeS005G008082F02AtanUp_exact q11EdgeS005G008082F02AtanH0_exact q11EdgeS005G008082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082F02AtanDown = N3.frac (69510114703) (1099511627776) := by simp only [q11EdgeS005G008082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G008082F02AtanUp = N3.frac (4344382169) (68719476736) := by simp only [q11EdgeS005G008082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G008082F02AtanH0 = N3.frac (8935604320652082487114548548778097104481780715838553080952152091864073094011193745684807512049604423726198538642888812900773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6222a8457fe6db5f
  have hBridge7 : q11EdgeS005G008082F02AtanP6 = N3.frac (12722605533090619986549363910010976787685292216773294161089664497208608176234043372754608665525672473007205411391689772172200722241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_94335ae9780cc610
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (69510114703 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G008082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (69510114703 : Int) * (8935604320652082487114548548778097104481780715838553080952152091864073094011193745684807512049604423726198538642888812900773 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (621114881269148645435149789125627720226600752931631273486538136360173113849494179628507181447044058118984275087218179340008237387365419 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanH0) = N3.frac (621114881269148645435149789125627720226600752931631273486538136360173113849494179628507181447044058118984275087218179340008237387365419) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (69510114703 : Int) * (12722605533090619986549363910010976787685292216773294161089664497208608176234043372754608665525672473007205411391689772172200722241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (884349769926151457358430602556551566501075139853984817684502738668757177649011993413649833412567255389940519491318658924681609670911353209423 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanP6) = N3.frac (884349769926151457358430602556551566501075139853984817684502738668757177649011993413649833412567255389940519491318658924681609670911353209423) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (884349769926151457358430602556551566501075139853984817684502738668757177649011993413649833412567255389940519491318658924681609670911353209423 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (884349769926151457358430602556551566501075139853984817684502738668757177649011993413649833412567255389940519491318658924681609670911353209423 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanP6) / (13 : Rat)) = N3.frac (884349769926151457358430602556551566501075139853984817684502738668757177649011993413649833412567255389940519491318658924681609670911353209423) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((621114881269148645435149789125627720226600752931631273486538136360173113849494179628507181447044058118984275087218179340008237387365419 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (884349769926151457358430602556551566501075139853984817684502738668757177649011993413649833412567255389940519491318658924681609670911353209423 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9761463619870928898066982356856013356210386602458832851040605809776041065278018024496873825443230450410495380292387099957116205238138568855939356590284015009977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanH0) - ((q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanP6) / (13 : Rat))) = N3.frac (9761463619870928898066982356856013356210386602458832851040605809776041065278018024496873825443230450410495380292387099957116205238138568855939356590284015009977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((621114881269148645435149789125627720226600752931631273486538136360173113849494179628507181447044058118984275087218179340008237387365419 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (884349769926151457358430602556551566501075139853984817684502738668757177649011993413649833412567255389940519491318658924681609670911353209423 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9761463619870935026610887945085612850134462319361188703491324997890827618881996998984114933096344807003840929383466952244916280076444916899494376005961756311367 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanH0) + ((q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanP6) / (13 : Rat))) = N3.frac (9761463619870935026610887945085612850134462319361188703491324997890827618881996998984114933096344807003840929383466952244916280076444916899494376005961756311367) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((4344382169 : Int) * 1099511627776 - (69510114703 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G008082F02AtanUp - q11EdgeS005G008082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((9761463619870935026610887945085612850134462319361188703491324997890827618881996998984114933096344807003840929383466952244916280076444916899494376005961756311367 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9761463620011554190059871815148196897350495495603634306827668623381278344128321868959251275454663995416335925224361356357280041404770370963967916817583597289287 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanH0) + ((q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G008082F02AtanUp - q11EdgeS005G008082F02AtanDown)) = N3.frac (9761463620011554190059871815148196897350495495603634306827668623381278344128321868959251275454663995416335925224361356357280041404770370963967916817583597289287) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G008082F02AtanSeries.lo = N3.frac (9761463619870928898066982356856013356210386602458832851040605809776041065278018024496873825443230450410495380292387099957116205238138568855939356590284015009977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a69aee0b1dfc6793
  have hBridge52 : q11EdgeS005G008082F02AtanSeries.hi = N3.frac (9761463620011554190059871815148196897350495495603634306827668623381278344128321868959251275454663995416335925224361356357280041404770370963967916817583597289287) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44a19bc286aab357
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (9761463619870928898066982356856013356210386602458832851040605809776041065278018024496873825443230450410495380292387099957116205238138568855939356590284015009977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9761463619870928898066982356856013356210386602458832851040605809776041065278018024496873825443230450410495380292387099957116205238138568855939356590284015009977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanH0) - ((q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanP6) / (13 : Rat))) = q11EdgeS005G008082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (9761463620011554190059871815148196897350495495603634306827668623381278344128321868959251275454663995416335925224361356357280041404770370963967916817583597289287 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9761463620011554190059871815148196897350495495603634306827668623381278344128321868959251275454663995416335925224361356357280041404770370963967916817583597289287 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanH0) + ((q11EdgeS005G008082F02AtanDown * q11EdgeS005G008082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G008082F02AtanUp - q11EdgeS005G008082F02AtanDown)) = q11EdgeS005G008082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3bba8cb359d75198 : q11EdgeS005G008082F02AtanShifted.lo = N3.frac (4543133160892988647249848148131515909546706252546722593878164403193915139479622777272712269279778952416250567365709869088781322013919117087943139046266746756520914240278284649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a7a7ace070ac7eaf : q11EdgeS005G008082F02AtanShifted.hi = N3.frac (4543133160906399720200412939705304252571100155767797920154844827569467552563316992187166752570220557209198455162642993328618601191895826201856743799450761887503064995623941783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F02AtanShifted_exact : atanS q11EdgeS005G008082F02AtanReduced = q11EdgeS005G008082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G008082F02AtanReduced q11EdgeS005G008082F02AtanRatio q11EdgeS005G008082F02AtanIndex q11EdgeS005G008082F02AtanSeries q11EdgeS005G008082F02AtanShifted
    q11EdgeS005G008082F02AtanIndex_exact q11EdgeS005G008082F02AtanRatio_exact q11EdgeS005G008082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G008082F02AtanSeries.lo = N3.frac (9761463619870928898066982356856013356210386602458832851040605809776041065278018024496873825443230450410495380292387099957116205238138568855939356590284015009977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a69aee0b1dfc6793
  have hBridge9 : q11EdgeS005G008082F02AtanSeries.hi = N3.frac (9761463620011554190059871815148196897350495495603634306827668623381278344128321868959251275454663995416335925224361356357280041404770370963967916817583597289287) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44a19bc286aab357
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9761463619870928898066982356856013356210386602458832851040605809776041065278018024496873825443230450410495380292387099957116205238138568855939356590284015009977 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4543133160892988647249848148131515909546706252546722593878164403193915139479622777272712269279778952416250567365709869088781322013919117087943139046266746756520914240278284649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G008082F02AtanSeries.lo) = N3.frac (4543133160892988647249848148131515909546706252546722593878164403193915139479622777272712269279778952416250567365709869088781322013919117087943139046266746756520914240278284649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9761463620011554190059871815148196897350495495603634306827668623381278344128321868959251275454663995416335925224361356357280041404770370963967916817583597289287 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4543133160906399720200412939705304252571100155767797920154844827569467552563316992187166752570220557209198455162642993328618601191895826201856743799450761887503064995623941783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G008082F02AtanSeries.hi) = N3.frac (4543133160906399720200412939705304252571100155767797920154844827569467552563316992187166752570220557209198455162642993328618601191895826201856743799450761887503064995623941783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G008082F02AtanShifted.lo = N3.frac (4543133160892988647249848148131515909546706252546722593878164403193915139479622777272712269279778952416250567365709869088781322013919117087943139046266746756520914240278284649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3bba8cb359d75198
  have hBridge21 : q11EdgeS005G008082F02AtanShifted.hi = N3.frac (4543133160906399720200412939705304252571100155767797920154844827569467552563316992187166752570220557209198455162642993328618601191895826201856743799450761887503064995623941783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7a7ace070ac7eaf
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4543133160892988647249848148131515909546706252546722593878164403193915139479622777272712269279778952416250567365709869088781322013919117087943139046266746756520914240278284649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4543133160892988647249848148131515909546706252546722593878164403193915139479622777272712269279778952416250567365709869088781322013919117087943139046266746756520914240278284649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G008082F02AtanSeries.lo) = q11EdgeS005G008082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4543133160906399720200412939705304252571100155767797920154844827569467552563316992187166752570220557209198455162642993328618601191895826201856743799450761887503064995623941783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4543133160906399720200412939705304252571100155767797920154844827569467552563316992187166752570220557209198455162642993328618601191895826201856743799450761887503064995623941783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G008082F02AtanSeries.hi) = q11EdgeS005G008082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G008082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_099923f9932b99ab : q11EdgeS005G008082F02AtanPositive.lo = N3.frac (18618239817554097209772555688160094204358332658164128637732937499103149601621384660421439195129666794277478370835210101081610614267836269205247028179164182255981854736522070377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3694a47654410cb0 : q11EdgeS005G008082F02AtanPositive.hi = N3.frac (18618239817567508282796845419700223402650098626332003565915417243960706941426216305173838851849632681732784709286553401700878738789075950018465728592902901152007597254499448471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082F02AtanPositive_exact : atanP q11EdgeS005G008082F02AtanMagnitude = q11EdgeS005G008082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G008082F02AtanMagnitude q11EdgeS005G008082F02AtanReduced q11EdgeS005G008082F02AtanShifted q11EdgeS005G008082F02AtanPositive
    q11EdgeS005G008082F02AtanReduced_exact q11EdgeS005G008082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082F02AtanMagnitude = N3.frac (9218044504792137552941) (2933632821575000000000) := by simp only [q11EdgeS005G008082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 2933632821575000000000 < (9218044504792137552941 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G008082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G008082F02AtanShifted.lo = N3.frac (4543133160892988647249848148131515909546706252546722593878164403193915139479622777272712269279778952416250567365709869088781322013919117087943139046266746756520914240278284649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3bba8cb359d75198
  have hBridge24 : q11EdgeS005G008082F02AtanShifted.hi = N3.frac (4543133160906399720200412939705304252571100155767797920154844827569467552563316992187166752570220557209198455162642993328618601191895826201856743799450761887503064995623941783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7a7ace070ac7eaf
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4543133160906399720200412939705304252571100155767797920154844827569467552563316992187166752570220557209198455162642993328618601191895826201856743799450761887503064995623941783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18618239817554097209772555688160094204358332658164128637732937499103149601621384660421439195129666794277478370835210101081610614267836269205247028179164182255981854736522070377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G008082F02AtanShifted.hi) = N3.frac (18618239817554097209772555688160094204358332658164128637732937499103149601621384660421439195129666794277478370835210101081610614267836269205247028179164182255981854736522070377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4543133160892988647249848148131515909546706252546722593878164403193915139479622777272712269279778952416250567365709869088781322013919117087943139046266746756520914240278284649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18618239817567508282796845419700223402650098626332003565915417243960706941426216305173838851849632681732784709286553401700878738789075950018465728592902901152007597254499448471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G008082F02AtanShifted.lo) = N3.frac (18618239817567508282796845419700223402650098626332003565915417243960706941426216305173838851849632681732784709286553401700878738789075950018465728592902901152007597254499448471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G008082F02AtanPositive.lo = N3.frac (18618239817554097209772555688160094204358332658164128637732937499103149601621384660421439195129666794277478370835210101081610614267836269205247028179164182255981854736522070377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_099923f9932b99ab
  have hBridge46 : q11EdgeS005G008082F02AtanPositive.hi = N3.frac (18618239817567508282796845419700223402650098626332003565915417243960706941426216305173838851849632681732784709286553401700878738789075950018465728592902901152007597254499448471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3694a47654410cb0
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18618239817554097209772555688160094204358332658164128637732937499103149601621384660421439195129666794277478370835210101081610614267836269205247028179164182255981854736522070377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18618239817554097209772555688160094204358332658164128637732937499103149601621384660421439195129666794277478370835210101081610614267836269205247028179164182255981854736522070377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G008082F02AtanShifted.hi) = q11EdgeS005G008082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18618239817567508282796845419700223402650098626332003565915417243960706941426216305173838851849632681732784709286553401700878738789075950018465728592902901152007597254499448471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18618239817567508282796845419700223402650098626332003565915417243960706941426216305173838851849632681732784709286553401700878738789075950018465728592902901152007597254499448471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G008082F02AtanShifted.lo) = q11EdgeS005G008082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G008082F02AtanValue_exact : atanI q11EdgeS005G008082F02AtanArgument = q11EdgeS005G008082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G008082F02AtanArgument q11EdgeS005G008082F02AtanMagnitude q11EdgeS005G008082F02AtanPositive q11EdgeS005G008082F02AtanValue
    q11EdgeS005G008082F02AtanMagnitude_exact q11EdgeS005G008082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082F02AtanArgument = N3.frac (9218044504792137552941) (2933632821575000000000) := by simp only [q11EdgeS005G008082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 2933632821575000000000 ≤ (9218044504792137552941 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G008082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082F02AtanPositive.lo = N3.frac (18618239817554097209772555688160094204358332658164128637732937499103149601621384660421439195129666794277478370835210101081610614267836269205247028179164182255981854736522070377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_099923f9932b99ab
  have hBridge10 : q11EdgeS005G008082F02AtanPositive.hi = N3.frac (18618239817567508282796845419700223402650098626332003565915417243960706941426216305173838851849632681732784709286553401700878738789075950018465728592902901152007597254499448471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3694a47654410cb0
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1388334203966 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18618239817554097209772555688160094204358332658164128637732937499103149601621384660421439195129666794277478370835210101081610614267836269205247028179164182255981854736522070377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 648655765039663288377538876814710501736180830300299978816811721092742408494663316898430167170236176563255863533924860688787267564488380902322554983079542472957197164899991552 rfl
  have hInt13 : (18618239817554097209772555688160094204358332658164128637732937499103149601621384660421439195129666794277478370835210101081610614267836269205247028179164182255981854736522070377 : Int) * 1099511627776 < ((1388334203966 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14096332228228507765096874112545209879423683266100685365410674246496292277410193215573259963711799099322913205118669479172231864546452372106395797543264649527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS005G008082F02AtanPositive.lo) = N3.frac (1388334203966) 1099511627776 := root129_rdn_cert (1388334203966 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1388334203968 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18618239817567508282796845419700223402650098626332003565915417243960706941426216305173838851849632681732784709286553401700878738789075950018465728592902901152007597254499448471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 649298502931098146832628166580268358477079450596716067071361697570507593936121826700049951464491540043938232565334942966670271838316337686747689782889203613317128443444330495 rfl
  have hInt17 : (18618239817567508282796845419700223402650098626332003565915417243960706941426216305173838851849632681732784709286553401700878738789075950018465728592902901152007597254499448471 : Int) * 1099511627776 ≤ (1388334203968 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14095689490337072906641784822779652022682784645804269277156124270018527091968734705771640179417543735842230836087259396894348860272624415321970662743454988386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS005G008082F02AtanPositive.hi) = N3.frac (1388334203968) 1099511627776 := root129_rup_cert (1388334203968 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G008082F02AtanValue.lo = N3.frac (694167101983) (549755813888) := by simp only [q11EdgeS005G008082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G008082F02AtanValue.hi = N3.frac (21692721937) (17179869184) := by simp only [q11EdgeS005G008082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1388334203966 : Int) * 549755813888 = (694167101983 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G008082F02AtanPositive.lo) = q11EdgeS005G008082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1388334203968 : Int) * 17179869184 = (21692721937 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G008082F02AtanPositive.hi) = q11EdgeS005G008082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G008082F02 : EV := ⟨⟨((721831370401 : Rat) / 274877906944), ((2887325481611 : Rat) / 1099511627776)⟩, ⟨((730220008933 : Rat) / 549755813888), ((1460440017867 : Rat) / 1099511627776)⟩, ⟨((694167101983 : Rat) / 549755813888), ((21692721937 : Rat) / 17179869184)⟩⟩
theorem q11EdgeS005G008082F02AtU_exact : edge q11EdgeS005G008082F02U q11EdgeS005G008082Y = q11EdgeS005G008082F02 := by
  refine q11Edge082_exact q11EdgeS005G008082F02U q11EdgeS005G008082Y q11EdgeS005G008082F02LogArgument q11EdgeS005G008082F02AtanArgument q11EdgeS005G008082F02LogValue q11EdgeS005G008082F02AtanValue q11EdgeS005G008082F02
    q11EdgeS005G008082F02LogArgument_exact q11EdgeS005G008082F02AtanArgument_exact q11EdgeS005G008082F02LogValue_exact q11EdgeS005G008082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082F02U = N3.frac (9218044504792137552941) (2562896631539764045000) := by simp only [q11EdgeS005G008082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 2562896631539764045000 ≤ (9218044504792137552941 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G008082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (512579326307952809 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 512579326307952809 ≤ (586726564315000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G008082F02LogValue.lo = N3.frac (730220008933) (274877906944) := by simp only [q11EdgeS005G008082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G008082F02LogValue.hi = N3.frac (1460440017867) (549755813888) := by simp only [q11EdgeS005G008082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (730220008933 : Int) * (549755813888 : Int) = (730220008933 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F02LogValue.lo) = N3.frac (730220008933) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1460440017867 : Int) * (1099511627776 : Int) = (1460440017867 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F02LogValue.hi) = N3.frac (1460440017867) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G008082F02AtanValue.lo = N3.frac (694167101983) (549755813888) := by simp only [q11EdgeS005G008082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G008082F02AtanValue.hi = N3.frac (21692721937) (17179869184) := by simp only [q11EdgeS005G008082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((730220008933 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (180464195045 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F02LogValue.lo) - (1 : Rat)) = N3.frac (180464195045) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (281793464716591326638890811392000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (9218044504792137552941 : Int) * (180464195045 : Int) * (281793464716591326638890811392000 : Int) = (332705396289259749707282727475469 : Int) * 2562896631539764045000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F02LogValue.lo) - (1 : Rat))) = N3.frac (332705396289259749707282727475469) (281793464716591326638890811392000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (4403022886196739478732668928 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (586726564315000000 : Int) * (694167101983 : Int) * (4403022886196739478732668928 : Int) = (6363848106359153336510078125 : Int) * 512579326307952809 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G008082Y * q11EdgeS005G008082F02AtanValue.lo) = N3.frac (6363848106359153336510078125) (4403022886196739478732668928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (281793464716591326638890811392000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (4403022886196739478732668928 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (281793464716591326638890811392000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((332705396289259749707282727475469 : Int) * 4403022886196739478732668928 + (6363848106359153336510078125 : Int) * 281793464716591326638890811392000) * (281793464716591326638890811392000 : Int) = (739991675096245563243927727475469 : Int) * 281793464716591326638890811392000 * 4403022886196739478732668928 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082F02AtanValue.lo)) = N3.frac (739991675096245563243927727475469) (281793464716591326638890811392000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1460440017867 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (360928390091 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F02LogValue.hi) - (1 : Rat)) = N3.frac (360928390091) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2817934647165913266388908113920000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (9218044504792137552941 : Int) * (360928390091 : Int) * (2817934647165913266388908113920000 : Int) = (3327053962901815541577619412307631 : Int) * 2562896631539764045000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F02LogValue.hi) - (1 : Rat))) = N3.frac (3327053962901815541577619412307631) (2817934647165913266388908113920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (137594465193648108710395904 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (586726564315000000 : Int) * (21692721937 : Int) * (137594465193648108710395904 : Int) = (198870253324010029346171875 : Int) * 512579326307952809 * 17179869184 := by decide +kernel
  have hBridge72 : (q11EdgeS005G008082Y * q11EdgeS005G008082F02AtanValue.hi) = N3.frac (198870253324010029346171875) (137594465193648108710395904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2817934647165913266388908113920000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (137594465193648108710395904 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2817934647165913266388908113920000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((3327053962901815541577619412307631 : Int) * 137594465193648108710395904 + (198870253324010029346171875 : Int) * 2817934647165913266388908113920000) * (2817934647165913266388908113920000 : Int) = (7399916750977540942587219412307631 : Int) * 2817934647165913266388908113920000 * 137594465193648108710395904 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082F02AtanValue.hi)) = N3.frac (7399916750977540942587219412307631) (2817934647165913266388908113920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (281793464716591326638890811392000 : Nat) := by decide +kernel
  have hInt79 : (2887325481604 : Int) * 281793464716591326638890811392000 ≤ (739991675096245563243927727475469 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (739991675096245563243927727475469 : Int) * 1099511627776 < ((2887325481604 : Int)+1) * 281793464716591326638890811392000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082F02AtanValue.lo))) = N3.frac (2887325481604) 1099511627776 := root129_rdn_cert (2887325481604 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2817934647165913266388908113920000 : Nat) := by decide +kernel
  have hInt83 : ((2887325481611 : Int)-1) * 2817934647165913266388908113920000 < (7399916750977540942587219412307631 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (7399916750977540942587219412307631 : Int) * 1099511627776 ≤ (2887325481611 : Int) * 2817934647165913266388908113920000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082F02AtanValue.hi))) = N3.frac (2887325481611) 1099511627776 := root129_rup_cert (2887325481611 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G008082F02.g.lo = N3.frac (721831370401) (274877906944) := by simp only [q11EdgeS005G008082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2887325481604 : Int) * 274877906944 = (721831370401 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082F02AtanValue.lo))) = q11EdgeS005G008082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G008082F02.g.hi = N3.frac (2887325481611) (1099511627776) := by simp only [q11EdgeS005G008082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2887325481611 : Int) * 1099511627776 = (2887325481611 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082F02AtanValue.hi))) = q11EdgeS005G008082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G008082F02.l.lo = N3.frac (730220008933) (549755813888) := by simp only [q11EdgeS005G008082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (730220008933 : Int) * 549755813888 = (730220008933 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F02LogValue.lo) = q11EdgeS005G008082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G008082F02.l.hi = N3.frac (1460440017867) (1099511627776) := by simp only [q11EdgeS005G008082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1460440017867 : Int) * 1099511627776 = (1460440017867 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082F02LogValue.hi) = q11EdgeS005G008082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G008082F02.a.lo = N3.frac (694167101983) (549755813888) := by simp only [q11EdgeS005G008082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (694167101983 : Int) * 549755813888 = (694167101983 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G008082F02AtanValue.lo = q11EdgeS005G008082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G008082F02.a.hi = N3.frac (21692721937) (17179869184) := by simp only [q11EdgeS005G008082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (21692721937 : Int) * 17179869184 = (21692721937 : Int) * 17179869184 := by decide +kernel
  have hBridge115 : q11EdgeS005G008082F02AtanValue.hi = q11EdgeS005G008082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G008082F02_exact : edge (q11EdgeS005G008082X + frequencyEdge 2) q11EdgeS005G008082Y = q11EdgeS005G008082F02 := by
  rw [q11EdgeS005G008082F02U_exact]
  exact q11EdgeS005G008082F02AtU_exact

end Li2Lean.P0.Q11Data
end
