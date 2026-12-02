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

def q11EdgeS005G008082P08U : Rat := ((-392817863481977615809 : Rat) / 2562896631539764045000)
def q11EdgeS005G008082P08LogArgument : Rat := ((8760507405692641388824780214474928006724481 : Rat) / 6568439143957869066222210014274762025000000)
def q11EdgeS005G008082P08AtanArgument : Rat := ((-392817863481977615809 : Rat) / 2933632821575000000000)
theorem q11EdgeS005G008082P08U_exact : q11EdgeS005G008082X - pinnedEdge 8 = q11EdgeS005G008082P08U := by
  have hBridge1 : q11EdgeS005G008082X = N3.frac (2810802925942727440441) (2562896631539764045000) := by simp only [q11EdgeS005G008082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((2810802925942727440441 : Int) * 32 - (40 : Int) * 2562896631539764045000) * (2562896631539764045000 : Int) = (-392817863481977615809 : Int) * 2562896631539764045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G008082X - pinnedEdge 8) = N3.frac (-392817863481977615809) (2562896631539764045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G008082P08U = N3.frac (-392817863481977615809) (2562896631539764045000) := by simp only [q11EdgeS005G008082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-392817863481977615809 : Int) * 2562896631539764045000 = (-392817863481977615809 : Int) * 2562896631539764045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G008082X - pinnedEdge 8) = q11EdgeS005G008082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G008082P08LogArgument_exact : q11EdgeS005G008082P08U ^ 2 + q11EdgeS005G008082Y ^ 2 = q11EdgeS005G008082P08LogArgument := by
  have hBridge1 : q11EdgeS005G008082P08U = N3.frac (-392817863481977615809) (2562896631539764045000) := by simp only [q11EdgeS005G008082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-392817863481977615809 : Int) * (-392817863481977615809 : Int) * (6568439143957869066222210014274762025000000 : Int) = (154305873870545603344155214474928006724481 : Int) * 2562896631539764045000 * 2562896631539764045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P08U * q11EdgeS005G008082P08U) = N3.frac (154305873870545603344155214474928006724481) (6568439143957869066222210014274762025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P08U ^ 2) = (q11EdgeS005G008082P08U * q11EdgeS005G008082P08U) := pow_two q11EdgeS005G008082P08U
  have hBridge8 : (q11EdgeS005G008082P08U ^ 2) = N3.frac (154305873870545603344155214474928006724481) (6568439143957869066222210014274762025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((154305873870545603344155214474928006724481 : Int) * 262737565758314762648888400570990481 + (344248061272883831419225000000000000 : Int) * 6568439143957869066222210014274762025000000) * (6568439143957869066222210014274762025000000 : Int) = (8760507405692641388824780214474928006724481 : Int) * 6568439143957869066222210014274762025000000 * 262737565758314762648888400570990481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G008082P08U ^ 2) + (q11EdgeS005G008082Y ^ 2)) = N3.frac (8760507405692641388824780214474928006724481) (6568439143957869066222210014274762025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G008082P08LogArgument = N3.frac (8760507405692641388824780214474928006724481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8760507405692641388824780214474928006724481 : Int) * 6568439143957869066222210014274762025000000 = (8760507405692641388824780214474928006724481 : Int) * 6568439143957869066222210014274762025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G008082P08U ^ 2) + (q11EdgeS005G008082Y ^ 2)) = q11EdgeS005G008082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G008082P08AtanArgument_exact : q11EdgeS005G008082P08U / q11EdgeS005G008082Y = q11EdgeS005G008082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G008082P08U = N3.frac (-392817863481977615809) (2562896631539764045000) := by simp only [q11EdgeS005G008082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082Y = N3.frac (586726564315000000) (512579326307952809) := by simp only [q11EdgeS005G008082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (586726564315000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-392817863481977615809 : Int) * 512579326307952809 * (2933632821575000000000 : Int) = (-392817863481977615809 : Int) * 2562896631539764045000 * (586726564315000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P08U / q11EdgeS005G008082Y) = N3.frac (-392817863481977615809) (2933632821575000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G008082P08AtanArgument = N3.frac (-392817863481977615809) (2933632821575000000000) := by simp only [q11EdgeS005G008082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-392817863481977615809 : Int) * 2933632821575000000000 = (-392817863481977615809 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G008082P08U / q11EdgeS005G008082Y) = q11EdgeS005G008082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G008082P08LogK : Int := 1
def q11EdgeS005G008082P08LogDown : Rat := ((733224404357 : Rat) / 1099511627776)
def q11EdgeS005G008082P08LogUp : Rat := ((366612202179 : Rat) / 549755813888)
def q11EdgeS005G008082P08LogY : Rat := ((-366287223419 : Rat) / 1832736032133)
theorem q11EdgeS005G008082P08LogK_exact : logRed q11EdgeS005G008082P08LogArgument = q11EdgeS005G008082P08LogK := by
  have hBridge1 : q11EdgeS005G008082P08LogArgument = N3.frac (8760507405692641388824780214474928006724481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (6568439143957869066222210014274762025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (1889146806712314748682701662403536533513921 : Int) * 8760507405692641388824780214474928006724481 + (-2519606900197535227385662032692988742890009 : Int) * 6568439143957869066222210014274762025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G008082P08LogArgument.num = (8760507405692641388824780214474928006724481 : Int) ∧ q11EdgeS005G008082P08LogArgument.den = (6568439143957869066222210014274762025000000 : Nat) := N3.canonical hInt2 (1889146806712314748682701662403536533513921) (-2519606900197535227385662032692988742890009) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 8760507405692641388824780214474928006724481 := by decide +kernel
  have hInt6 : (8760507405692641388824780214474928006724481 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 8760507405692641388824780214474928006724481 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6568439143957869066222210014274762025000000 := by decide +kernel
  have hInt9 : (6568439143957869066222210014274762025000000 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 6568439143957869066222210014274762025000000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8760507405692641388824780214474928006724481 : Int) * 1 * (6568439143957869066222210014274762025000000 : Int) = (8760507405692641388824780214474928006724481 : Int) * 6568439143957869066222210014274762025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082P08LogArgument / pow2z (0 : Int)) = N3.frac (8760507405692641388824780214474928006724481) (6568439143957869066222210014274762025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := by decide +kernel
  have hInt40 : 0 < (6568439143957869066222210014274762025000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 6568439143957869066222210014274762025000000 < (8760507405692641388824780214474928006724481 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G008082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 142 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G008082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G008082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8760507405692641388824780214474928006724481 : Int) - (Nat.log2 6568439143957869066222210014274762025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G008082P08LogArgument (0) he hBridge42
theorem q11EdgeS005G008082P08LogDown_exact : rdn (q11EdgeS005G008082P08LogArgument / pow2z q11EdgeS005G008082P08LogK) = q11EdgeS005G008082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G008082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G008082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G008082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P08LogArgument = N3.frac (8760507405692641388824780214474928006724481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (13136878287915738132444420028549524050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8760507405692641388824780214474928006724481 : Int) * 1 * (13136878287915738132444420028549524050000000 : Int) = (8760507405692641388824780214474928006724481 : Int) * 6568439143957869066222210014274762025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P08LogArgument / pow2z q11EdgeS005G008082P08LogK) = N3.frac (8760507405692641388824780214474928006724481) (13136878287915738132444420028549524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13136878287915738132444420028549524050000000 : Nat) := by decide +kernel
  have hInt17 : (733224404357 : Int) * 13136878287915738132444420028549524050000000 ≤ (8760507405692641388824780214474928006724481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (8760507405692641388824780214474928006724481 : Int) * 1099511627776 < ((733224404357 : Int)+1) * 13136878287915738132444420028549524050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G008082P08LogArgument / pow2z q11EdgeS005G008082P08LogK)) = N3.frac (733224404357) 1099511627776 := root129_rdn_cert (733224404357 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G008082P08LogDown = N3.frac (733224404357) (1099511627776) := by simp only [q11EdgeS005G008082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (733224404357 : Int) * 1099511627776 = (733224404357 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G008082P08LogArgument / pow2z q11EdgeS005G008082P08LogK)) = q11EdgeS005G008082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G008082P08LogUp_exact : rup (q11EdgeS005G008082P08LogArgument / pow2z q11EdgeS005G008082P08LogK) = q11EdgeS005G008082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G008082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G008082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G008082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P08LogArgument = N3.frac (8760507405692641388824780214474928006724481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (13136878287915738132444420028549524050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8760507405692641388824780214474928006724481 : Int) * 1 * (13136878287915738132444420028549524050000000 : Int) = (8760507405692641388824780214474928006724481 : Int) * 6568439143957869066222210014274762025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P08LogArgument / pow2z q11EdgeS005G008082P08LogK) = N3.frac (8760507405692641388824780214474928006724481) (13136878287915738132444420028549524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13136878287915738132444420028549524050000000 : Nat) := by decide +kernel
  have hInt17 : ((733224404358 : Int)-1) * 13136878287915738132444420028549524050000000 < (8760507405692641388824780214474928006724481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (8760507405692641388824780214474928006724481 : Int) * 1099511627776 ≤ (733224404358 : Int) * 13136878287915738132444420028549524050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G008082P08LogArgument / pow2z q11EdgeS005G008082P08LogK)) = N3.frac (733224404358) 1099511627776 := root129_rup_cert (733224404358 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G008082P08LogUp = N3.frac (366612202179) (549755813888) := by simp only [q11EdgeS005G008082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (733224404358 : Int) * 549755813888 = (366612202179 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G008082P08LogArgument / pow2z q11EdgeS005G008082P08LogK)) = q11EdgeS005G008082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G008082P08LogY_exact : logCoordinate q11EdgeS005G008082P08LogDown = q11EdgeS005G008082P08LogY := by
  have hBridge1 : q11EdgeS005G008082P08LogDown = N3.frac (733224404357) (1099511627776) := by simp only [q11EdgeS005G008082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((733224404357 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-366287223419 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G008082P08LogDown - (1 : Rat)) = N3.frac (-366287223419) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((733224404357 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1832736032133 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G008082P08LogDown + (1 : Rat)) = N3.frac (1832736032133) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1832736032133 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1832736032133 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-366287223419 : Int) * 1099511627776 * (1832736032133 : Int) = (-366287223419 : Int) * 1099511627776 * (1832736032133 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G008082P08LogDown - (1 : Rat)) / (q11EdgeS005G008082P08LogDown + (1 : Rat))) = N3.frac (-366287223419) (1832736032133) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G008082P08LogDown = ((q11EdgeS005G008082P08LogDown - (1 : Rat)) / (q11EdgeS005G008082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G008082P08LogDown = N3.frac (-366287223419) (1832736032133) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G008082P08LogY = N3.frac (-366287223419) (1832736032133) := by simp only [q11EdgeS005G008082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1832736032133 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1832736032133 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-366287223419 : Int) * 1832736032133 = (-366287223419 : Int) * 1832736032133 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G008082P08LogDown = q11EdgeS005G008082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G008082P08LogH0 : Rat := ((18539686763152354639490186391202749987267448891157938966359173862727608825807778518729491131698456882284976203667595354676812 : Rat) / 18290155719471388762405759056282779250712024285964415469570912260610329400888754737256123643138778434460444789215408557951985)
def q11EdgeS005G008082P08LogH1 : Rat := ((1859863377097447303254159362000255973488908953579125552763009564079458198232909068969460845732693907 : Rat) / 5445246774258949482480174933089776900867944691807028763296658003426314603558454667692297417577139865)
def q11EdgeS005G008082P08LogH2 : Rat := ((333773153053972200798288534266549180961224155179580866993437266411287848032 : Rat) / 1621129578520310271971680643204543667697100648209944115264917838341968806785)
def q11EdgeS005G008082P08LogH3 : Rat := ((14231942316770128403561974295860816015197587990735 : Rat) / 96526795544949199717301306806880954139637507958613)
def q11EdgeS005G008082P08LogH4 : Rat := ((471057184797836354225588 : Rat) / 4105348333140526765980731)
def q11EdgeS005G008082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G008082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G008082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G008082P08LogP1 : Rat := ((134166330040000422049561 : Rat) / 3358921363478612808529689)
def q11EdgeS005G008082P08LogP2 : Rat := ((18000604116402319651281388726403005831940292721 : Rat) / 11282352726033023343580672224180890743593994436721)
def q11EdgeS005G008082P08LogP3 : Rat := ((2415074992800623792902461571168029147479345535517616089680321109545481 : Rat) / 37896535601773486877260066984002319504607547620492200097101975441760309769)
def q11EdgeS005G008082P08LogP4 : Rat := ((324021748555440134997768762267179067535875638038415951384104032596236414352703862703165583841 : Rat) / 127291483034624793096939154280020758721588317470813659401740057222952808914353485738261498073231841)
def q11EdgeS005G008082P08LogP5 : Rat := ((43472808856827211142809530697833783023839834769747854637865081155354989888360394981084690047145313758947970402743801 : Rat) / 427562081753876620419874887029987047419242126165401920067891455442838869111685175676117176073374041325049358708931628627449)
def q11EdgeS005G008082P08LogP6 : Rat := ((5832587220850933065118842529299394523308982096588834253780550043898872689494102354443249624000112879019104618991651697780812359014407521361 : Rat) / 1436147410616485377163583173539070727073474384851489217193623248030824760593545521288067936887307672092567912826899883188825905515558837202836833361)
theorem q11EdgeS005G008082P08LogH6_exact : hsum (q11EdgeS005G008082P08LogY ^ 2) 6 0 = q11EdgeS005G008082P08LogH6 := by
  have hBridge1 : q11EdgeS005G008082P08LogY = N3.frac (-366287223419) (1832736032133) := by simp only [q11EdgeS005G008082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1832736032133 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1832736032133 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3358921363478612808529689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-366287223419 : Int) * (-366287223419 : Int) * (3358921363478612808529689 : Int) = (134166330040000422049561 : Int) * 1832736032133 * 1832736032133 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogY) = N3.frac (134166330040000422049561) (3358921363478612808529689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P08LogY ^ 2) = (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogY) := pow_two q11EdgeS005G008082P08LogY
  have hBridge8 : (q11EdgeS005G008082P08LogY ^ 2) = N3.frac (134166330040000422049561) (3358921363478612808529689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G008082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G008082P08LogH5_exact : hsum (q11EdgeS005G008082P08LogY ^ 2) 5 1 = q11EdgeS005G008082P08LogH5 := by
  have hBridge1 : q11EdgeS005G008082P08LogY = N3.frac (-366287223419) (1832736032133) := by simp only [q11EdgeS005G008082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1832736032133 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1832736032133 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3358921363478612808529689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-366287223419 : Int) * (-366287223419 : Int) * (3358921363478612808529689 : Int) = (134166330040000422049561 : Int) * 1832736032133 * 1832736032133 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogY) = N3.frac (134166330040000422049561) (3358921363478612808529689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P08LogY ^ 2) = (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogY) := pow_two q11EdgeS005G008082P08LogY
  have hBridge8 : (q11EdgeS005G008082P08LogY ^ 2) = N3.frac (134166330040000422049561) (3358921363478612808529689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3358921363478612808529689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (134166330040000422049561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3358921363478612808529689 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P08LogY ^ 2) * q11EdgeS005G008082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G008082P08LogY ^ 2) * q11EdgeS005G008082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G008082P08LogY ^ 2) * q11EdgeS005G008082P08LogH6)) = q11EdgeS005G008082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P08LogY ^ 2) 5 0 q11EdgeS005G008082P08LogH6 q11EdgeS005G008082P08LogH5 q11EdgeS005G008082P08LogH6_exact hBridge32
theorem q11EdgeS005G008082P08LogH4_exact : hsum (q11EdgeS005G008082P08LogY ^ 2) 4 2 = q11EdgeS005G008082P08LogH4 := by
  have hBridge1 : q11EdgeS005G008082P08LogY = N3.frac (-366287223419) (1832736032133) := by simp only [q11EdgeS005G008082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1832736032133 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1832736032133 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3358921363478612808529689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-366287223419 : Int) * (-366287223419 : Int) * (3358921363478612808529689 : Int) = (134166330040000422049561 : Int) * 1832736032133 * 1832736032133 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogY) = N3.frac (134166330040000422049561) (3358921363478612808529689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P08LogY ^ 2) = (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogY) := pow_two q11EdgeS005G008082P08LogY
  have hBridge8 : (q11EdgeS005G008082P08LogY ^ 2) = N3.frac (134166330040000422049561) (3358921363478612808529689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P08LogH4 = N3.frac (471057184797836354225588) (4105348333140526765980731) := by simp only [q11EdgeS005G008082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3358921363478612808529689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (36948134998264740893826579 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (134166330040000422049561 : Int) * (1 : Int) * (36948134998264740893826579 : Int) = (134166330040000422049561 : Int) * 3358921363478612808529689 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P08LogY ^ 2) * q11EdgeS005G008082P08LogH5) = N3.frac (134166330040000422049561) (36948134998264740893826579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (36948134998264740893826579 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4105348333140526765980731 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 36948134998264740893826579 + (134166330040000422049561 : Int) * 9) * (4105348333140526765980731 : Int) = (471057184797836354225588 : Int) * 9 * 36948134998264740893826579 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G008082P08LogY ^ 2) * q11EdgeS005G008082P08LogH5)) = N3.frac (471057184797836354225588) (4105348333140526765980731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4105348333140526765980731 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4105348333140526765980731 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (471057184797836354225588 : Int) * 4105348333140526765980731 = (471057184797836354225588 : Int) * 4105348333140526765980731 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G008082P08LogY ^ 2) * q11EdgeS005G008082P08LogH5)) = q11EdgeS005G008082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P08LogY ^ 2) 4 1 q11EdgeS005G008082P08LogH5 q11EdgeS005G008082P08LogH4 q11EdgeS005G008082P08LogH5_exact hBridge32
theorem q11EdgeS005G008082P08LogH3_exact : hsum (q11EdgeS005G008082P08LogY ^ 2) 3 3 = q11EdgeS005G008082P08LogH3 := by
  have hBridge1 : q11EdgeS005G008082P08LogY = N3.frac (-366287223419) (1832736032133) := by simp only [q11EdgeS005G008082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1832736032133 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1832736032133 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3358921363478612808529689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-366287223419 : Int) * (-366287223419 : Int) * (3358921363478612808529689 : Int) = (134166330040000422049561 : Int) * 1832736032133 * 1832736032133 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogY) = N3.frac (134166330040000422049561) (3358921363478612808529689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P08LogY ^ 2) = (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogY) := pow_two q11EdgeS005G008082P08LogY
  have hBridge8 : (q11EdgeS005G008082P08LogY ^ 2) = N3.frac (134166330040000422049561) (3358921363478612808529689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P08LogH3 = N3.frac (14231942316770128403561974295860816015197587990735) (96526795544949199717301306806880954139637507958613) := by simp only [q11EdgeS005G008082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P08LogH4 = N3.frac (471057184797836354225588) (4105348333140526765980731) := by simp only [q11EdgeS005G008082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3358921363478612808529689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4105348333140526765980731 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13789542220707028531043043829554422019948215422659 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (134166330040000422049561 : Int) * (471057184797836354225588 : Int) * (13789542220707028531043043829554422019948215422659 : Int) = (63200013723299981788418638043770570749910366868 : Int) * 3358921363478612808529689 * 4105348333140526765980731 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P08LogY ^ 2) * q11EdgeS005G008082P08LogH4) = N3.frac (63200013723299981788418638043770570749910366868) (13789542220707028531043043829554422019948215422659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13789542220707028531043043829554422019948215422659 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (96526795544949199717301306806880954139637507958613 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13789542220707028531043043829554422019948215422659 + (63200013723299981788418638043770570749910366868 : Int) * 7) * (96526795544949199717301306806880954139637507958613 : Int) = (14231942316770128403561974295860816015197587990735 : Int) * 7 * 13789542220707028531043043829554422019948215422659 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G008082P08LogY ^ 2) * q11EdgeS005G008082P08LogH4)) = N3.frac (14231942316770128403561974295860816015197587990735) (96526795544949199717301306806880954139637507958613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96526795544949199717301306806880954139637507958613 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (96526795544949199717301306806880954139637507958613 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (14231942316770128403561974295860816015197587990735 : Int) * 96526795544949199717301306806880954139637507958613 = (14231942316770128403561974295860816015197587990735 : Int) * 96526795544949199717301306806880954139637507958613 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G008082P08LogY ^ 2) * q11EdgeS005G008082P08LogH4)) = q11EdgeS005G008082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P08LogY ^ 2) 3 2 q11EdgeS005G008082P08LogH4 q11EdgeS005G008082P08LogH3 q11EdgeS005G008082P08LogH4_exact hBridge32
theorem q11EdgeS005G008082P08LogH2_exact : hsum (q11EdgeS005G008082P08LogY ^ 2) 2 4 = q11EdgeS005G008082P08LogH2 := by
  have hBridge1 : q11EdgeS005G008082P08LogY = N3.frac (-366287223419) (1832736032133) := by simp only [q11EdgeS005G008082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1832736032133 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1832736032133 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3358921363478612808529689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-366287223419 : Int) * (-366287223419 : Int) * (3358921363478612808529689 : Int) = (134166330040000422049561 : Int) * 1832736032133 * 1832736032133 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogY) = N3.frac (134166330040000422049561) (3358921363478612808529689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P08LogY ^ 2) = (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogY) := pow_two q11EdgeS005G008082P08LogY
  have hBridge8 : (q11EdgeS005G008082P08LogY ^ 2) = N3.frac (134166330040000422049561) (3358921363478612808529689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P08LogH2 = N3.frac (333773153053972200798288534266549180961224155179580866993437266411287848032) (1621129578520310271971680643204543667697100648209944115264917838341968806785) := by simp only [q11EdgeS005G008082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P08LogH3 = N3.frac (14231942316770128403561974295860816015197587990735) (96526795544949199717301306806880954139637507958613) := by simp only [q11EdgeS005G008082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3358921363478612808529689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (96526795544949199717301306806880954139637507958613 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (324225915704062054394336128640908733539420129641988823052983567668393761357 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (134166330040000422049561 : Int) * (14231942316770128403561974295860816015197587990735 : Int) * (324225915704062054394336128640908733539420129641988823052983567668393761357 : Int) = (1909447469982029280790481125128089484360805107518408788090739748578817335 : Int) * 3358921363478612808529689 * 96526795544949199717301306806880954139637507958613 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P08LogY ^ 2) * q11EdgeS005G008082P08LogH3) = N3.frac (1909447469982029280790481125128089484360805107518408788090739748578817335) (324225915704062054394336128640908733539420129641988823052983567668393761357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (324225915704062054394336128640908733539420129641988823052983567668393761357 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1621129578520310271971680643204543667697100648209944115264917838341968806785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 324225915704062054394336128640908733539420129641988823052983567668393761357 + (1909447469982029280790481125128089484360805107518408788090739748578817335 : Int) * 5) * (1621129578520310271971680643204543667697100648209944115264917838341968806785 : Int) = (333773153053972200798288534266549180961224155179580866993437266411287848032 : Int) * 5 * 324225915704062054394336128640908733539420129641988823052983567668393761357 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G008082P08LogY ^ 2) * q11EdgeS005G008082P08LogH3)) = N3.frac (333773153053972200798288534266549180961224155179580866993437266411287848032) (1621129578520310271971680643204543667697100648209944115264917838341968806785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1621129578520310271971680643204543667697100648209944115264917838341968806785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1621129578520310271971680643204543667697100648209944115264917838341968806785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (333773153053972200798288534266549180961224155179580866993437266411287848032 : Int) * 1621129578520310271971680643204543667697100648209944115264917838341968806785 = (333773153053972200798288534266549180961224155179580866993437266411287848032 : Int) * 1621129578520310271971680643204543667697100648209944115264917838341968806785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G008082P08LogY ^ 2) * q11EdgeS005G008082P08LogH3)) = q11EdgeS005G008082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P08LogY ^ 2) 2 3 q11EdgeS005G008082P08LogH3 q11EdgeS005G008082P08LogH2 q11EdgeS005G008082P08LogH3_exact hBridge32
theorem q11EdgeS005G008082P08LogH1_exact : hsum (q11EdgeS005G008082P08LogY ^ 2) 1 5 = q11EdgeS005G008082P08LogH1 := by
  have hBridge1 : q11EdgeS005G008082P08LogY = N3.frac (-366287223419) (1832736032133) := by simp only [q11EdgeS005G008082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1832736032133 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1832736032133 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3358921363478612808529689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-366287223419 : Int) * (-366287223419 : Int) * (3358921363478612808529689 : Int) = (134166330040000422049561 : Int) * 1832736032133 * 1832736032133 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogY) = N3.frac (134166330040000422049561) (3358921363478612808529689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P08LogY ^ 2) = (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogY) := pow_two q11EdgeS005G008082P08LogY
  have hBridge8 : (q11EdgeS005G008082P08LogY ^ 2) = N3.frac (134166330040000422049561) (3358921363478612808529689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P08LogH1 = N3.frac (1859863377097447303254159362000255973488908953579125552763009564079458198232909068969460845732693907) (5445246774258949482480174933089776900867944691807028763296658003426314603558454667692297417577139865) := by simp only [q11EdgeS005G008082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P08LogH2 = N3.frac (333773153053972200798288534266549180961224155179580866993437266411287848032) (1621129578520310271971680643204543667697100648209944115264917838341968806785) := by simp only [q11EdgeS005G008082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3358921363478612808529689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1621129578520310271971680643204543667697100648209944115264917838341968806785 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5445246774258949482480174933089776900867944691807028763296658003426314603558454667692297417577139865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (134166330040000422049561 : Int) * (333773153053972200798288534266549180961224155179580866993437266411287848032 : Int) * (5445246774258949482480174933089776900867944691807028763296658003426314603558454667692297417577139865 : Int) = (44781119011130809094101050970330339866260722976782631664123562937353330380090846405361706540313952 : Int) * 3358921363478612808529689 * 1621129578520310271971680643204543667697100648209944115264917838341968806785 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P08LogY ^ 2) * q11EdgeS005G008082P08LogH2) = N3.frac (44781119011130809094101050970330339866260722976782631664123562937353330380090846405361706540313952) (5445246774258949482480174933089776900867944691807028763296658003426314603558454667692297417577139865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5445246774258949482480174933089776900867944691807028763296658003426314603558454667692297417577139865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5445246774258949482480174933089776900867944691807028763296658003426314603558454667692297417577139865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5445246774258949482480174933089776900867944691807028763296658003426314603558454667692297417577139865 + (44781119011130809094101050970330339866260722976782631664123562937353330380090846405361706540313952 : Int) * 3) * (5445246774258949482480174933089776900867944691807028763296658003426314603558454667692297417577139865 : Int) = (1859863377097447303254159362000255973488908953579125552763009564079458198232909068969460845732693907 : Int) * 3 * 5445246774258949482480174933089776900867944691807028763296658003426314603558454667692297417577139865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G008082P08LogY ^ 2) * q11EdgeS005G008082P08LogH2)) = N3.frac (1859863377097447303254159362000255973488908953579125552763009564079458198232909068969460845732693907) (5445246774258949482480174933089776900867944691807028763296658003426314603558454667692297417577139865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5445246774258949482480174933089776900867944691807028763296658003426314603558454667692297417577139865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5445246774258949482480174933089776900867944691807028763296658003426314603558454667692297417577139865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1859863377097447303254159362000255973488908953579125552763009564079458198232909068969460845732693907 : Int) * 5445246774258949482480174933089776900867944691807028763296658003426314603558454667692297417577139865 = (1859863377097447303254159362000255973488908953579125552763009564079458198232909068969460845732693907 : Int) * 5445246774258949482480174933089776900867944691807028763296658003426314603558454667692297417577139865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G008082P08LogY ^ 2) * q11EdgeS005G008082P08LogH2)) = q11EdgeS005G008082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P08LogY ^ 2) 1 4 q11EdgeS005G008082P08LogH2 q11EdgeS005G008082P08LogH1 q11EdgeS005G008082P08LogH2_exact hBridge32
theorem q11EdgeS005G008082P08LogH0_exact : hsum (q11EdgeS005G008082P08LogY ^ 2) 0 6 = q11EdgeS005G008082P08LogH0 := by
  have hBridge1 : q11EdgeS005G008082P08LogY = N3.frac (-366287223419) (1832736032133) := by simp only [q11EdgeS005G008082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1832736032133 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1832736032133 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3358921363478612808529689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-366287223419 : Int) * (-366287223419 : Int) * (3358921363478612808529689 : Int) = (134166330040000422049561 : Int) * 1832736032133 * 1832736032133 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogY) = N3.frac (134166330040000422049561) (3358921363478612808529689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P08LogY ^ 2) = (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogY) := pow_two q11EdgeS005G008082P08LogY
  have hBridge8 : (q11EdgeS005G008082P08LogY ^ 2) = N3.frac (134166330040000422049561) (3358921363478612808529689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P08LogH0 = N3.frac (18539686763152354639490186391202749987267448891157938966359173862727608825807778518729491131698456882284976203667595354676812) (18290155719471388762405759056282779250712024285964415469570912260610329400888754737256123643138778434460444789215408557951985) := by simp only [q11EdgeS005G008082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P08LogH1 = N3.frac (1859863377097447303254159362000255973488908953579125552763009564079458198232909068969460845732693907) (5445246774258949482480174933089776900867944691807028763296658003426314603558454667692297417577139865) := by simp only [q11EdgeS005G008082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3358921363478612808529689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5445246774258949482480174933089776900867944691807028763296658003426314603558454667692297417577139865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (18290155719471388762405759056282779250712024285964415469570912260610329400888754737256123643138778434460444789215408557951985 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (134166330040000422049561 : Int) * (1859863377097447303254159362000255973488908953579125552763009564079458198232909068969460845732693907 : Int) * (18290155719471388762405759056282779250712024285964415469570912260610329400888754737256123643138778434460444789215408557951985 : Int) = (249531043680965877084427334919970736555424605193523496788261602117279424919023781473367488559678447824531414452186796724827 : Int) * 3358921363478612808529689 * 5445246774258949482480174933089776900867944691807028763296658003426314603558454667692297417577139865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P08LogY ^ 2) * q11EdgeS005G008082P08LogH1) = N3.frac (249531043680965877084427334919970736555424605193523496788261602117279424919023781473367488559678447824531414452186796724827) (18290155719471388762405759056282779250712024285964415469570912260610329400888754737256123643138778434460444789215408557951985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18290155719471388762405759056282779250712024285964415469570912260610329400888754737256123643138778434460444789215408557951985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (18290155719471388762405759056282779250712024285964415469570912260610329400888754737256123643138778434460444789215408557951985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 18290155719471388762405759056282779250712024285964415469570912260610329400888754737256123643138778434460444789215408557951985 + (249531043680965877084427334919970736555424605193523496788261602117279424919023781473367488559678447824531414452186796724827 : Int) * 1) * (18290155719471388762405759056282779250712024285964415469570912260610329400888754737256123643138778434460444789215408557951985 : Int) = (18539686763152354639490186391202749987267448891157938966359173862727608825807778518729491131698456882284976203667595354676812 : Int) * 1 * 18290155719471388762405759056282779250712024285964415469570912260610329400888754737256123643138778434460444789215408557951985 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G008082P08LogY ^ 2) * q11EdgeS005G008082P08LogH1)) = N3.frac (18539686763152354639490186391202749987267448891157938966359173862727608825807778518729491131698456882284976203667595354676812) (18290155719471388762405759056282779250712024285964415469570912260610329400888754737256123643138778434460444789215408557951985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18290155719471388762405759056282779250712024285964415469570912260610329400888754737256123643138778434460444789215408557951985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18290155719471388762405759056282779250712024285964415469570912260610329400888754737256123643138778434460444789215408557951985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (18539686763152354639490186391202749987267448891157938966359173862727608825807778518729491131698456882284976203667595354676812 : Int) * 18290155719471388762405759056282779250712024285964415469570912260610329400888754737256123643138778434460444789215408557951985 = (18539686763152354639490186391202749987267448891157938966359173862727608825807778518729491131698456882284976203667595354676812 : Int) * 18290155719471388762405759056282779250712024285964415469570912260610329400888754737256123643138778434460444789215408557951985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G008082P08LogY ^ 2) * q11EdgeS005G008082P08LogH1)) = q11EdgeS005G008082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P08LogY ^ 2) 0 5 q11EdgeS005G008082P08LogH1 q11EdgeS005G008082P08LogH0 q11EdgeS005G008082P08LogH1_exact hBridge32
theorem q11EdgeS005G008082P08LogP0_exact : (q11EdgeS005G008082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G008082P08LogP0 := by
  have hBridge1 : q11EdgeS005G008082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G008082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G008082P08LogP1_exact : (q11EdgeS005G008082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G008082P08LogP1 := by
  have hBridge1 : q11EdgeS005G008082P08LogP1 = N3.frac (134166330040000422049561) (3358921363478612808529689) := by simp only [q11EdgeS005G008082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P08LogY = N3.frac (-366287223419) (1832736032133) := by simp only [q11EdgeS005G008082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1832736032133 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1832736032133 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3358921363478612808529689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-366287223419 : Int) * (-366287223419 : Int) * (3358921363478612808529689 : Int) = (134166330040000422049561 : Int) * 1832736032133 * 1832736032133 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogY) = N3.frac (134166330040000422049561) (3358921363478612808529689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P08LogY ^ 2) = (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogY) := pow_two q11EdgeS005G008082P08LogY
  have hBridge10 : (q11EdgeS005G008082P08LogY ^ 2) = N3.frac (134166330040000422049561) (3358921363478612808529689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3358921363478612808529689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3358921363478612808529689 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (134166330040000422049561 : Int) * (3358921363478612808529689 : Int) = (134166330040000422049561 : Int) * 1 * 3358921363478612808529689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P08LogP0 * (q11EdgeS005G008082P08LogY ^ 2)) = N3.frac (134166330040000422049561) (3358921363478612808529689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3358921363478612808529689 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3358921363478612808529689 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (134166330040000422049561 : Int) * 3358921363478612808529689 = (134166330040000422049561 : Int) * 3358921363478612808529689 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P08LogP0 * (q11EdgeS005G008082P08LogY ^ 2)) = q11EdgeS005G008082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P08LogY ^ 2) 0 q11EdgeS005G008082P08LogP0 q11EdgeS005G008082P08LogP1 q11EdgeS005G008082P08LogP0_exact hBridge19
theorem q11EdgeS005G008082P08LogP2_exact : (q11EdgeS005G008082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G008082P08LogP2 := by
  have hBridge1 : q11EdgeS005G008082P08LogP2 = N3.frac (18000604116402319651281388726403005831940292721) (11282352726033023343580672224180890743593994436721) := by simp only [q11EdgeS005G008082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P08LogP1 = N3.frac (134166330040000422049561) (3358921363478612808529689) := by simp only [q11EdgeS005G008082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P08LogY = N3.frac (-366287223419) (1832736032133) := by simp only [q11EdgeS005G008082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1832736032133 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1832736032133 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3358921363478612808529689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-366287223419 : Int) * (-366287223419 : Int) * (3358921363478612808529689 : Int) = (134166330040000422049561 : Int) * 1832736032133 * 1832736032133 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogY) = N3.frac (134166330040000422049561) (3358921363478612808529689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P08LogY ^ 2) = (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogY) := pow_two q11EdgeS005G008082P08LogY
  have hBridge10 : (q11EdgeS005G008082P08LogY ^ 2) = N3.frac (134166330040000422049561) (3358921363478612808529689) := hBridge9.trans hBridge8
  have hInt11 : (3358921363478612808529689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3358921363478612808529689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11282352726033023343580672224180890743593994436721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (134166330040000422049561 : Int) * (134166330040000422049561 : Int) * (11282352726033023343580672224180890743593994436721 : Int) = (18000604116402319651281388726403005831940292721 : Int) * 3358921363478612808529689 * 3358921363478612808529689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P08LogP1 * (q11EdgeS005G008082P08LogY ^ 2)) = N3.frac (18000604116402319651281388726403005831940292721) (11282352726033023343580672224180890743593994436721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11282352726033023343580672224180890743593994436721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11282352726033023343580672224180890743593994436721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18000604116402319651281388726403005831940292721 : Int) * 11282352726033023343580672224180890743593994436721 = (18000604116402319651281388726403005831940292721 : Int) * 11282352726033023343580672224180890743593994436721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P08LogP1 * (q11EdgeS005G008082P08LogY ^ 2)) = q11EdgeS005G008082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P08LogY ^ 2) 1 q11EdgeS005G008082P08LogP1 q11EdgeS005G008082P08LogP2 q11EdgeS005G008082P08LogP1_exact hBridge19
theorem q11EdgeS005G008082P08LogP3_exact : (q11EdgeS005G008082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G008082P08LogP3 := by
  have hBridge1 : q11EdgeS005G008082P08LogP3 = N3.frac (2415074992800623792902461571168029147479345535517616089680321109545481) (37896535601773486877260066984002319504607547620492200097101975441760309769) := by simp only [q11EdgeS005G008082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P08LogP2 = N3.frac (18000604116402319651281388726403005831940292721) (11282352726033023343580672224180890743593994436721) := by simp only [q11EdgeS005G008082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P08LogY = N3.frac (-366287223419) (1832736032133) := by simp only [q11EdgeS005G008082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1832736032133 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1832736032133 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3358921363478612808529689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-366287223419 : Int) * (-366287223419 : Int) * (3358921363478612808529689 : Int) = (134166330040000422049561 : Int) * 1832736032133 * 1832736032133 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogY) = N3.frac (134166330040000422049561) (3358921363478612808529689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P08LogY ^ 2) = (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogY) := pow_two q11EdgeS005G008082P08LogY
  have hBridge10 : (q11EdgeS005G008082P08LogY ^ 2) = N3.frac (134166330040000422049561) (3358921363478612808529689) := hBridge9.trans hBridge8
  have hInt11 : (11282352726033023343580672224180890743593994436721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3358921363478612808529689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (37896535601773486877260066984002319504607547620492200097101975441760309769 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18000604116402319651281388726403005831940292721 : Int) * (134166330040000422049561 : Int) * (37896535601773486877260066984002319504607547620492200097101975441760309769 : Int) = (2415074992800623792902461571168029147479345535517616089680321109545481 : Int) * 11282352726033023343580672224180890743593994436721 * 3358921363478612808529689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P08LogP2 * (q11EdgeS005G008082P08LogY ^ 2)) = N3.frac (2415074992800623792902461571168029147479345535517616089680321109545481) (37896535601773486877260066984002319504607547620492200097101975441760309769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37896535601773486877260066984002319504607547620492200097101975441760309769 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (37896535601773486877260066984002319504607547620492200097101975441760309769 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2415074992800623792902461571168029147479345535517616089680321109545481 : Int) * 37896535601773486877260066984002319504607547620492200097101975441760309769 = (2415074992800623792902461571168029147479345535517616089680321109545481 : Int) * 37896535601773486877260066984002319504607547620492200097101975441760309769 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P08LogP2 * (q11EdgeS005G008082P08LogY ^ 2)) = q11EdgeS005G008082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P08LogY ^ 2) 2 q11EdgeS005G008082P08LogP2 q11EdgeS005G008082P08LogP3 q11EdgeS005G008082P08LogP2_exact hBridge19
theorem q11EdgeS005G008082P08LogP4_exact : (q11EdgeS005G008082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G008082P08LogP4 := by
  have hBridge1 : q11EdgeS005G008082P08LogP4 = N3.frac (324021748555440134997768762267179067535875638038415951384104032596236414352703862703165583841) (127291483034624793096939154280020758721588317470813659401740057222952808914353485738261498073231841) := by simp only [q11EdgeS005G008082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P08LogP3 = N3.frac (2415074992800623792902461571168029147479345535517616089680321109545481) (37896535601773486877260066984002319504607547620492200097101975441760309769) := by simp only [q11EdgeS005G008082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P08LogY = N3.frac (-366287223419) (1832736032133) := by simp only [q11EdgeS005G008082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1832736032133 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1832736032133 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3358921363478612808529689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-366287223419 : Int) * (-366287223419 : Int) * (3358921363478612808529689 : Int) = (134166330040000422049561 : Int) * 1832736032133 * 1832736032133 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogY) = N3.frac (134166330040000422049561) (3358921363478612808529689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P08LogY ^ 2) = (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogY) := pow_two q11EdgeS005G008082P08LogY
  have hBridge10 : (q11EdgeS005G008082P08LogY ^ 2) = N3.frac (134166330040000422049561) (3358921363478612808529689) := hBridge9.trans hBridge8
  have hInt11 : (37896535601773486877260066984002319504607547620492200097101975441760309769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3358921363478612808529689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (127291483034624793096939154280020758721588317470813659401740057222952808914353485738261498073231841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2415074992800623792902461571168029147479345535517616089680321109545481 : Int) * (134166330040000422049561 : Int) * (127291483034624793096939154280020758721588317470813659401740057222952808914353485738261498073231841 : Int) = (324021748555440134997768762267179067535875638038415951384104032596236414352703862703165583841 : Int) * 37896535601773486877260066984002319504607547620492200097101975441760309769 * 3358921363478612808529689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P08LogP3 * (q11EdgeS005G008082P08LogY ^ 2)) = N3.frac (324021748555440134997768762267179067535875638038415951384104032596236414352703862703165583841) (127291483034624793096939154280020758721588317470813659401740057222952808914353485738261498073231841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127291483034624793096939154280020758721588317470813659401740057222952808914353485738261498073231841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (127291483034624793096939154280020758721588317470813659401740057222952808914353485738261498073231841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (324021748555440134997768762267179067535875638038415951384104032596236414352703862703165583841 : Int) * 127291483034624793096939154280020758721588317470813659401740057222952808914353485738261498073231841 = (324021748555440134997768762267179067535875638038415951384104032596236414352703862703165583841 : Int) * 127291483034624793096939154280020758721588317470813659401740057222952808914353485738261498073231841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P08LogP3 * (q11EdgeS005G008082P08LogY ^ 2)) = q11EdgeS005G008082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P08LogY ^ 2) 3 q11EdgeS005G008082P08LogP3 q11EdgeS005G008082P08LogP4 q11EdgeS005G008082P08LogP3_exact hBridge19
theorem q11EdgeS005G008082P08LogP5_exact : (q11EdgeS005G008082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G008082P08LogP5 := by
  have hBridge1 : q11EdgeS005G008082P08LogP5 = N3.frac (43472808856827211142809530697833783023839834769747854637865081155354989888360394981084690047145313758947970402743801) (427562081753876620419874887029987047419242126165401920067891455442838869111685175676117176073374041325049358708931628627449) := by simp only [q11EdgeS005G008082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P08LogP4 = N3.frac (324021748555440134997768762267179067535875638038415951384104032596236414352703862703165583841) (127291483034624793096939154280020758721588317470813659401740057222952808914353485738261498073231841) := by simp only [q11EdgeS005G008082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P08LogY = N3.frac (-366287223419) (1832736032133) := by simp only [q11EdgeS005G008082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1832736032133 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1832736032133 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3358921363478612808529689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-366287223419 : Int) * (-366287223419 : Int) * (3358921363478612808529689 : Int) = (134166330040000422049561 : Int) * 1832736032133 * 1832736032133 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogY) = N3.frac (134166330040000422049561) (3358921363478612808529689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P08LogY ^ 2) = (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogY) := pow_two q11EdgeS005G008082P08LogY
  have hBridge10 : (q11EdgeS005G008082P08LogY ^ 2) = N3.frac (134166330040000422049561) (3358921363478612808529689) := hBridge9.trans hBridge8
  have hInt11 : (127291483034624793096939154280020758721588317470813659401740057222952808914353485738261498073231841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3358921363478612808529689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (427562081753876620419874887029987047419242126165401920067891455442838869111685175676117176073374041325049358708931628627449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (324021748555440134997768762267179067535875638038415951384104032596236414352703862703165583841 : Int) * (134166330040000422049561 : Int) * (427562081753876620419874887029987047419242126165401920067891455442838869111685175676117176073374041325049358708931628627449 : Int) = (43472808856827211142809530697833783023839834769747854637865081155354989888360394981084690047145313758947970402743801 : Int) * 127291483034624793096939154280020758721588317470813659401740057222952808914353485738261498073231841 * 3358921363478612808529689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P08LogP4 * (q11EdgeS005G008082P08LogY ^ 2)) = N3.frac (43472808856827211142809530697833783023839834769747854637865081155354989888360394981084690047145313758947970402743801) (427562081753876620419874887029987047419242126165401920067891455442838869111685175676117176073374041325049358708931628627449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (427562081753876620419874887029987047419242126165401920067891455442838869111685175676117176073374041325049358708931628627449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (427562081753876620419874887029987047419242126165401920067891455442838869111685175676117176073374041325049358708931628627449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (43472808856827211142809530697833783023839834769747854637865081155354989888360394981084690047145313758947970402743801 : Int) * 427562081753876620419874887029987047419242126165401920067891455442838869111685175676117176073374041325049358708931628627449 = (43472808856827211142809530697833783023839834769747854637865081155354989888360394981084690047145313758947970402743801 : Int) * 427562081753876620419874887029987047419242126165401920067891455442838869111685175676117176073374041325049358708931628627449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P08LogP4 * (q11EdgeS005G008082P08LogY ^ 2)) = q11EdgeS005G008082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P08LogY ^ 2) 4 q11EdgeS005G008082P08LogP4 q11EdgeS005G008082P08LogP5 q11EdgeS005G008082P08LogP4_exact hBridge19
theorem q11EdgeS005G008082P08LogP6_exact : (q11EdgeS005G008082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G008082P08LogP6 := by
  have hBridge1 : q11EdgeS005G008082P08LogP6 = N3.frac (5832587220850933065118842529299394523308982096588834253780550043898872689494102354443249624000112879019104618991651697780812359014407521361) (1436147410616485377163583173539070727073474384851489217193623248030824760593545521288067936887307672092567912826899883188825905515558837202836833361) := by simp only [q11EdgeS005G008082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P08LogP5 = N3.frac (43472808856827211142809530697833783023839834769747854637865081155354989888360394981084690047145313758947970402743801) (427562081753876620419874887029987047419242126165401920067891455442838869111685175676117176073374041325049358708931628627449) := by simp only [q11EdgeS005G008082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P08LogY = N3.frac (-366287223419) (1832736032133) := by simp only [q11EdgeS005G008082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1832736032133 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1832736032133 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3358921363478612808529689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-366287223419 : Int) * (-366287223419 : Int) * (3358921363478612808529689 : Int) = (134166330040000422049561 : Int) * 1832736032133 * 1832736032133 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogY) = N3.frac (134166330040000422049561) (3358921363478612808529689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P08LogY ^ 2) = (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogY) := pow_two q11EdgeS005G008082P08LogY
  have hBridge10 : (q11EdgeS005G008082P08LogY ^ 2) = N3.frac (134166330040000422049561) (3358921363478612808529689) := hBridge9.trans hBridge8
  have hInt11 : (427562081753876620419874887029987047419242126165401920067891455442838869111685175676117176073374041325049358708931628627449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3358921363478612808529689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1436147410616485377163583173539070727073474384851489217193623248030824760593545521288067936887307672092567912826899883188825905515558837202836833361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (43472808856827211142809530697833783023839834769747854637865081155354989888360394981084690047145313758947970402743801 : Int) * (134166330040000422049561 : Int) * (1436147410616485377163583173539070727073474384851489217193623248030824760593545521288067936887307672092567912826899883188825905515558837202836833361 : Int) = (5832587220850933065118842529299394523308982096588834253780550043898872689494102354443249624000112879019104618991651697780812359014407521361 : Int) * 427562081753876620419874887029987047419242126165401920067891455442838869111685175676117176073374041325049358708931628627449 * 3358921363478612808529689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P08LogP5 * (q11EdgeS005G008082P08LogY ^ 2)) = N3.frac (5832587220850933065118842529299394523308982096588834253780550043898872689494102354443249624000112879019104618991651697780812359014407521361) (1436147410616485377163583173539070727073474384851489217193623248030824760593545521288067936887307672092567912826899883188825905515558837202836833361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1436147410616485377163583173539070727073474384851489217193623248030824760593545521288067936887307672092567912826899883188825905515558837202836833361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1436147410616485377163583173539070727073474384851489217193623248030824760593545521288067936887307672092567912826899883188825905515558837202836833361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5832587220850933065118842529299394523308982096588834253780550043898872689494102354443249624000112879019104618991651697780812359014407521361 : Int) * 1436147410616485377163583173539070727073474384851489217193623248030824760593545521288067936887307672092567912826899883188825905515558837202836833361 = (5832587220850933065118842529299394523308982096588834253780550043898872689494102354443249624000112879019104618991651697780812359014407521361 : Int) * 1436147410616485377163583173539070727073474384851489217193623248030824760593545521288067936887307672092567912826899883188825905515558837202836833361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P08LogP5 * (q11EdgeS005G008082P08LogY ^ 2)) = q11EdgeS005G008082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P08LogY ^ 2) 5 q11EdgeS005G008082P08LogP5 q11EdgeS005G008082P08LogP6 q11EdgeS005G008082P08LogP5_exact hBridge19
def q11EdgeS005G008082P08LogPositive : QI := ⟨((316634712789 : Rat) / 1099511627776), ((316634716509 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G008082P08LogPositive_exact : logPos q11EdgeS005G008082P08LogArgument q11EdgeS005G008082P08LogK = q11EdgeS005G008082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G008082P08LogArgument q11EdgeS005G008082P08LogK q11EdgeS005G008082P08LogDown q11EdgeS005G008082P08LogUp q11EdgeS005G008082P08LogY q11EdgeS005G008082P08LogH0 q11EdgeS005G008082P08LogP6 q11EdgeS005G008082P08LogPositive
    q11EdgeS005G008082P08LogDown_exact q11EdgeS005G008082P08LogUp_exact q11EdgeS005G008082P08LogY_exact q11EdgeS005G008082P08LogH0_exact q11EdgeS005G008082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P08LogDown = N3.frac (733224404357) (1099511627776) := by simp only [q11EdgeS005G008082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G008082P08LogUp = N3.frac (366612202179) (549755813888) := by simp only [q11EdgeS005G008082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G008082P08LogY = N3.frac (-366287223419) (1832736032133) := by simp only [q11EdgeS005G008082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G008082P08LogH0 = N3.frac (18539686763152354639490186391202749987267448891157938966359173862727608825807778518729491131698456882284976203667595354676812) (18290155719471388762405759056282779250712024285964415469570912260610329400888754737256123643138778434460444789215408557951985) := by simp only [q11EdgeS005G008082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G008082P08LogP6 = N3.frac (5832587220850933065118842529299394523308982096588834253780550043898872689494102354443249624000112879019104618991651697780812359014407521361) (1436147410616485377163583173539070727073474384851489217193623248030824760593545521288067936887307672092567912826899883188825905515558837202836833361) := by simp only [q11EdgeS005G008082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (733224404357 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G008082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1832736032133 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-366287223419 : Int) * 1 < (0 : Int) * 1832736032133 := by decide +kernel
  have hBridge16 : q11EdgeS005G008082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G008082P08LogY) = N3.frac (366287223419) (1832736032133) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-366287223419) (1832736032133))
  have hInt18 : (1832736032133 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (18290155719471388762405759056282779250712024285964415469570912260610329400888754737256123643138778434460444789215408557951985 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (33521027420398688888630616332159731468367498204890755330934077736584056335058967440898194993482613257837665175724963430725412373631134005 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-366287223419 : Int) * (18539686763152354639490186391202749987267448891157938966359173862727608825807778518729491131698456882284976203667595354676812 : Int) * (33521027420398688888630616332159731468367498204890755330934077736584056335058967440898194993482613257837665175724963430725412373631134005 : Int) = (-6790850387533063460570863102932435020713431457301731803786368641657172890718290023437937994180611828979055261939890946888991983582660228 : Int) * 1832736032133 * 18290155719471388762405759056282779250712024285964415469570912260610329400888754737256123643138778434460444789215408557951985 := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogH0) = N3.frac (-6790850387533063460570863102932435020713431457301731803786368641657172890718290023437937994180611828979055261939890946888991983582660228) (33521027420398688888630616332159731468367498204890755330934077736584056335058967440898194993482613257837665175724963430725412373631134005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (33521027420398688888630616332159731468367498204890755330934077736584056335058967440898194993482613257837665175724963430725412373631134005 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (33521027420398688888630616332159731468367498204890755330934077736584056335058967440898194993482613257837665175724963430725412373631134005 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-6790850387533063460570863102932435020713431457301731803786368641657172890718290023437937994180611828979055261939890946888991983582660228 : Int) * (33521027420398688888630616332159731468367498204890755330934077736584056335058967440898194993482613257837665175724963430725412373631134005 : Int) = (-13581700775066126921141726205864870041426862914603463607572737283314345781436580046875875988361223657958110523879781893777983967165320456 : Int) * 1 * 33521027420398688888630616332159731468367498204890755330934077736584056335058967440898194993482613257837665175724963430725412373631134005 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogH0)) = N3.frac (-13581700775066126921141726205864870041426862914603463607572737283314345781436580046875875988361223657958110523879781893777983967165320456) (33521027420398688888630616332159731468367498204890755330934077736584056335058967440898194993482613257837665175724963430725412373631134005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1832736032133 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1436147410616485377163583173539070727073474384851489217193623248030824760593545521288067936887307672092567912826899883188825905515558837202836833361 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2632079106891339689540801395536720443384690823247131350395475313185717477405664276655806713928583729720101973633205927182729981277506062991230482465461662389013 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (366287223419 : Int) * (5832587220850933065118842529299394523308982096588834253780550043898872689494102354443249624000112879019104618991651697780812359014407521361 : Int) * (2632079106891339689540801395536720443384690823247131350395475313185717477405664276655806713928583729720101973633205927182729981277506062991230482465461662389013 : Int) = (2136402178474630014917799949316166375300702128382705370095276479326296638658963683184808502382517090598490091145929995920871083037626726416670621953259 : Int) * 1832736032133 * 1436147410616485377163583173539070727073474384851489217193623248030824760593545521288067936887307672092567912826899883188825905515558837202836833361 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G008082P08LogY) * q11EdgeS005G008082P08LogP6) = N3.frac (2136402178474630014917799949316166375300702128382705370095276479326296638658963683184808502382517090598490091145929995920871083037626726416670621953259) (2632079106891339689540801395536720443384690823247131350395475313185717477405664276655806713928583729720101973633205927182729981277506062991230482465461662389013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1832736032133 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1832736032133 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3358921363478612808529689 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-366287223419 : Int) * (-366287223419 : Int) * (3358921363478612808529689 : Int) = (134166330040000422049561 : Int) * 1832736032133 * 1832736032133 := by decide +kernel
  have hBridge37 : (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogY) = N3.frac (134166330040000422049561) (3358921363478612808529689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G008082P08LogY ^ 2) = (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogY) := pow_two q11EdgeS005G008082P08LogY
  have hBridge39 : (q11EdgeS005G008082P08LogY ^ 2) = N3.frac (134166330040000422049561) (3358921363478612808529689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3358921363478612808529689 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3358921363478612808529689 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3358921363478612808529689 - (134166330040000422049561 : Int) * 1) * (3358921363478612808529689 : Int) = (3224755033438612386480128 : Int) * 1 * 3358921363478612808529689 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G008082P08LogY ^ 2)) = N3.frac (3224755033438612386480128) (3358921363478612808529689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2632079106891339689540801395536720443384690823247131350395475313185717477405664276655806713928583729720101973633205927182729981277506062991230482465461662389013 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3358921363478612808529689 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (2526945239219947403244303140720397781091676445105567821776340366594319977217876416335271661694875071658895910126720083578261676613611764883083709461064922955776 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3224755033438612386480128 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2136402178474630014917799949316166375300702128382705370095276479326296638658963683184808502382517090598490091145929995920871083037626726416670621953259 : Int) * 3358921363478612808529689 * (2526945239219947403244303140720397781091676445105567821776340366594319977217876416335271661694875071658895910126720083578261676613611764883083709461064922955776 : Int) = (2136402178474630014917799949316166375300702128382705370095276479326296638658963683184808502382517090598490091145929995920871083037626726416670621953259 : Int) * 2632079106891339689540801395536720443384690823247131350395475313185717477405664276655806713928583729720101973633205927182729981277506062991230482465461662389013 * (3224755033438612386480128 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G008082P08LogY) * q11EdgeS005G008082P08LogP6) / ((1 : Rat) - (q11EdgeS005G008082P08LogY ^ 2))) = N3.frac (2136402178474630014917799949316166375300702128382705370095276479326296638658963683184808502382517090598490091145929995920871083037626726416670621953259) (2526945239219947403244303140720397781091676445105567821776340366594319977217876416335271661694875071658895910126720083578261676613611764883083709461064922955776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2526945239219947403244303140720397781091676445105567821776340366594319977217876416335271661694875071658895910126720083578261676613611764883083709461064922955776 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1263472619609973701622151570360198890545838222552783910888170183297159988608938208167635830847437535829447955063360041789130838306805882441541854730532461477888 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (2136402178474630014917799949316166375300702128382705370095276479326296638658963683184808502382517090598490091145929995920871083037626726416670621953259 : Int) * (1263472619609973701622151570360198890545838222552783910888170183297159988608938208167635830847437535829447955063360041789130838306805882441541854730532461477888 : Int) = (2136402178474630014917799949316166375300702128382705370095276479326296638658963683184808502382517090598490091145929995920871083037626726416670621953259 : Int) * 1 * 2526945239219947403244303140720397781091676445105567821776340366594319977217876416335271661694875071658895910126720083578261676613611764883083709461064922955776 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G008082P08LogY) * q11EdgeS005G008082P08LogP6) / ((1 : Rat) - (q11EdgeS005G008082P08LogY ^ 2)))) = N3.frac (2136402178474630014917799949316166375300702128382705370095276479326296638658963683184808502382517090598490091145929995920871083037626726416670621953259) (1263472619609973701622151570360198890545838222552783910888170183297159988608938208167635830847437535829447955063360041789130838306805882441541854730532461477888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G008082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G008082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G008082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G008082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((366612202179 : Int) * 1099511627776 - (733224404357 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G008082P08LogUp - q11EdgeS005G008082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (733224404357 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (733224404357 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (733224404357 : Int) = (1 : Int) * 1099511627776 * (733224404357 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G008082P08LogUp - q11EdgeS005G008082P08LogDown) / q11EdgeS005G008082P08LogDown) = N3.frac (1) (733224404357) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (33521027420398688888630616332159731468367498204890755330934077736584056335058967440898194993482613257837665175724963430725412373631134005 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1263472619609973701622151570360198890545838222552783910888170183297159988608938208167635830847437535829447955063360041789130838306805882441541854730532461477888 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (486436958549839875124528354588676572860147715682821805691945520569406595614441210144539794876263451294337462699393616088815372748120264739993614071254997668986880 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-13581700775066126921141726205864870041426862914603463607572737283314345781436580046875875988361223657958110523879781893777983967165320456 : Int) * 1263472619609973701622151570360198890545838222552783910888170183297159988608938208167635830847437535829447955063360041789130838306805882441541854730532461477888 - (2136402178474630014917799949316166375300702128382705370095276479326296638658963683184808502382517090598490091145929995920871083037626726416670621953259 : Int) * 33521027420398688888630616332159731468367498204890755330934077736584056335058967440898194993482613257837665175724963430725412373631134005) * (486436958549839875124528354588676572860147715682821805691945520569406595614441210144539794876263451294337462699393616088815372748120264739993614071254997668986880 : Int) = (-197089461539247020200539557641134183442325667104467273330464927236577220044809447316963998535288057306232376310815340679450059366124003549851469751733824933547371 : Int) * 33521027420398688888630616332159731468367498204890755330934077736584056335058967440898194993482613257837665175724963430725412373631134005 * 1263472619609973701622151570360198890545838222552783910888170183297159988608938208167635830847437535829447955063360041789130838306805882441541854730532461477888 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G008082P08LogY) * q11EdgeS005G008082P08LogP6) / ((1 : Rat) - (q11EdgeS005G008082P08LogY ^ 2))))) = N3.frac (-197089461539247020200539557641134183442325667104467273330464927236577220044809447316963998535288057306232376310815340679450059366124003549851469751733824933547371) (486436958549839875124528354588676572860147715682821805691945520569406595614441210144539794876263451294337462699393616088815372748120264739993614071254997668986880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G008082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (486436958549839875124528354588676572860147715682821805691945520569406595614441210144539794876263451294337462699393616088815372748120264739993614071254997668986880 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (46390243391975390922978244265430123601927539413721256798929740960064563332981225027517299163462014321740862150134431465989625239192987894057618529439449088000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-197089461539247020200539557641134183442325667104467273330464927236577220044809447316963998535288057306232376310815340679450059366124003549851469751733824933547371 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 486436958549839875124528354588676572860147715682821805691945520569406595614441210144539794876263451294337462699393616088815372748120264739993614071254997668986880) * (46390243391975390922978244265430123601927539413721256798929740960064563332981225027517299163462014321740862150134431465989625239192987894057618529439449088000000000000000000000 : Int) = (13359350662205645748198882357068606747064271140979480080962987754782680728786884210197451718226686251694110430854857608198318501854957723804562406990869049773256596018492914821 : Int) * 486436958549839875124528354588676572860147715682821805691945520569406595614441210144539794876263451294337462699393616088815372748120264739993614071254997668986880 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G008082P08LogY) * q11EdgeS005G008082P08LogP6) / ((1 : Rat) - (q11EdgeS005G008082P08LogY ^ 2))))) + ((q11EdgeS005G008082P08LogK : Rat) * L2.lo)) = N3.frac (13359350662205645748198882357068606747064271140979480080962987754782680728786884210197451718226686251694110430854857608198318501854957723804562406990869049773256596018492914821) (46390243391975390922978244265430123601927539413721256798929740960064563332981225027517299163462014321740862150134431465989625239192987894057618529439449088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (33521027420398688888630616332159731468367498204890755330934077736584056335058967440898194993482613257837665175724963430725412373631134005 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1263472619609973701622151570360198890545838222552783910888170183297159988608938208167635830847437535829447955063360041789130838306805882441541854730532461477888 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (486436958549839875124528354588676572860147715682821805691945520569406595614441210144539794876263451294337462699393616088815372748120264739993614071254997668986880 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-13581700775066126921141726205864870041426862914603463607572737283314345781436580046875875988361223657958110523879781893777983967165320456 : Int) * 1263472619609973701622151570360198890545838222552783910888170183297159988608938208167635830847437535829447955063360041789130838306805882441541854730532461477888 + (2136402178474630014917799949316166375300702128382705370095276479326296638658963683184808502382517090598490091145929995920871083037626726416670621953259 : Int) * 33521027420398688888630616332159731468367498204890755330934077736584056335058967440898194993482613257837665175724963430725412373631134005) * (486436958549839875124528354588676572860147715682821805691945520569406595614441210144539794876263451294337462699393616088815372748120264739993614071254997668986880 : Int) = (-197089459894217342775074446154428222468877558122926634475781792263214330963561035549561962482985510471694216549977970497083962507053269610878890410897446029537941 : Int) * 33521027420398688888630616332159731468367498204890755330934077736584056335058967440898194993482613257837665175724963430725412373631134005 * 1263472619609973701622151570360198890545838222552783910888170183297159988608938208167635830847437535829447955063360041789130838306805882441541854730532461477888 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082P08LogY) * q11EdgeS005G008082P08LogP6) / ((1 : Rat) - (q11EdgeS005G008082P08LogY ^ 2))))) = N3.frac (-197089459894217342775074446154428222468877558122926634475781792263214330963561035549561962482985510471694216549977970497083962507053269610878890410897446029537941) (486436958549839875124528354588676572860147715682821805691945520569406595614441210144539794876263451294337462699393616088815372748120264739993614071254997668986880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (486436958549839875124528354588676572860147715682821805691945520569406595614441210144539794876263451294337462699393616088815372748120264739993614071254997668986880 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (733224404357 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (486436958549839875124528354588676572860147715682821805691945520569406595614441210144539794876263451294337462699393616088815372748120264739993614071254997668986880 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-197089459894217342775074446154428222468877558122926634475781792263214330963561035549561962482985510471694216549977970497083962507053269610878890410897446029537941 : Int) * 733224404357 + (1 : Int) * 486436958549839875124528354588676572860147715682821805691945520569406595614441210144539794876263451294337462699393616088815372748120264739993614071254997668986880) * (486436958549839875124528354588676572860147715682821805691945520569406595614441210144539794876263451294337462699393616088815372748120264739993614071254997668986880 : Int) = (-197089459893553921105447369286065202308704222736127006100898412800767280370744420114079390220323530801544098757320941843792119281846560122593330050004099979326101 : Int) * 486436958549839875124528354588676572860147715682821805691945520569406595614441210144539794876263451294337462699393616088815372748120264739993614071254997668986880 * 733224404357 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082P08LogY) * q11EdgeS005G008082P08LogP6) / ((1 : Rat) - (q11EdgeS005G008082P08LogY ^ 2))))) + ((q11EdgeS005G008082P08LogUp - q11EdgeS005G008082P08LogDown) / q11EdgeS005G008082P08LogDown)) = N3.frac (-197089459893553921105447369286065202308704222736127006100898412800767280370744420114079390220323530801544098757320941843792119281846560122593330050004099979326101) (486436958549839875124528354588676572860147715682821805691945520569406595614441210144539794876263451294337462699393616088815372748120264739993614071254997668986880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G008082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (486436958549839875124528354588676572860147715682821805691945520569406595614441210144539794876263451294337462699393616088815372748120264739993614071254997668986880 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (46390243391975390922978244265430123601927539413721256798929740960064563332981225027517299163462014321740862150134431465989625239192987894057618529439449088000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-197089459893553921105447369286065202308704222736127006100898412800767280370744420114079390220323530801544098757320941843792119281846560122593330050004099979326101 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 486436958549839875124528354588676572860147715682821805691945520569406595614441210144539794876263451294337462699393616088815372748120264739993614071254997668986880) * (46390243391975390922978244265430123601927539413721256798929740960064563332981225027517299163462014321740862150134431465989625239192987894057618529439449088000000000000000000000 : Int) = (13359350819151169877644780919845059861454260299889177022570144713505058647007115526139645217847025427379308008175973320073497558687923292666233385010377909308594388803303457659 : Int) * 486436958549839875124528354588676572860147715682821805691945520569406595614441210144539794876263451294337462699393616088815372748120264739993614071254997668986880 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082P08LogY) * q11EdgeS005G008082P08LogP6) / ((1 : Rat) - (q11EdgeS005G008082P08LogY ^ 2))))) + ((q11EdgeS005G008082P08LogUp - q11EdgeS005G008082P08LogDown) / q11EdgeS005G008082P08LogDown)) + ((q11EdgeS005G008082P08LogK : Rat) * L2.hi)) = N3.frac (13359350819151169877644780919845059861454260299889177022570144713505058647007115526139645217847025427379308008175973320073497558687923292666233385010377909308594388803303457659) (46390243391975390922978244265430123601927539413721256798929740960064563332981225027517299163462014321740862150134431465989625239192987894057618529439449088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (46390243391975390922978244265430123601927539413721256798929740960064563332981225027517299163462014321740862150134431465989625239192987894057618529439449088000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (316634712789 : Int) * 46390243391975390922978244265430123601927539413721256798929740960064563332981225027517299163462014321740862150134431465989625239192987894057618529439449088000000000000000000000 ≤ (13359350662205645748198882357068606747064271140979480080962987754782680728786884210197451718226686251694110430854857608198318501854957723804562406990869049773256596018492914821 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (13359350662205645748198882357068606747064271140979480080962987754782680728786884210197451718226686251694110430854857608198318501854957723804562406990869049773256596018492914821 : Int) * 1099511627776 < ((316634712789 : Int)+1) * 46390243391975390922978244265430123601927539413721256798929740960064563332981225027517299163462014321740862150134431465989625239192987894057618529439449088000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G008082P08LogY) * q11EdgeS005G008082P08LogP6) / ((1 : Rat) - (q11EdgeS005G008082P08LogY ^ 2))))) + ((q11EdgeS005G008082P08LogK : Rat) * L2.lo))) = N3.frac (316634712789) 1099511627776 := root129_rdn_cert (316634712789 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (46390243391975390922978244265430123601927539413721256798929740960064563332981225027517299163462014321740862150134431465989625239192987894057618529439449088000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((316634716509 : Int)-1) * 46390243391975390922978244265430123601927539413721256798929740960064563332981225027517299163462014321740862150134431465989625239192987894057618529439449088000000000000000000000 < (13359350819151169877644780919845059861454260299889177022570144713505058647007115526139645217847025427379308008175973320073497558687923292666233385010377909308594388803303457659 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (13359350819151169877644780919845059861454260299889177022570144713505058647007115526139645217847025427379308008175973320073497558687923292666233385010377909308594388803303457659 : Int) * 1099511627776 ≤ (316634716509 : Int) * 46390243391975390922978244265430123601927539413721256798929740960064563332981225027517299163462014321740862150134431465989625239192987894057618529439449088000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082P08LogY) * q11EdgeS005G008082P08LogP6) / ((1 : Rat) - (q11EdgeS005G008082P08LogY ^ 2))))) + ((q11EdgeS005G008082P08LogUp - q11EdgeS005G008082P08LogDown) / q11EdgeS005G008082P08LogDown)) + ((q11EdgeS005G008082P08LogK : Rat) * L2.hi))) = N3.frac (316634716509) 1099511627776 := root129_rup_cert (316634716509 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G008082P08LogPositive.lo = N3.frac (316634712789) (1099511627776) := by simp only [q11EdgeS005G008082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G008082P08LogPositive.hi = N3.frac (316634716509) (1099511627776) := by simp only [q11EdgeS005G008082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (316634712789 : Int) * 1099511627776 = (316634712789 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G008082P08LogY) * q11EdgeS005G008082P08LogP6) / ((1 : Rat) - (q11EdgeS005G008082P08LogY ^ 2))))) + ((q11EdgeS005G008082P08LogK : Rat) * L2.lo))) = q11EdgeS005G008082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (316634716509 : Int) * 1099511627776 = (316634716509 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G008082P08LogY * q11EdgeS005G008082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082P08LogY) * q11EdgeS005G008082P08LogP6) / ((1 : Rat) - (q11EdgeS005G008082P08LogY ^ 2))))) + ((q11EdgeS005G008082P08LogUp - q11EdgeS005G008082P08LogDown) / q11EdgeS005G008082P08LogDown)) + ((q11EdgeS005G008082P08LogK : Rat) * L2.hi))) = q11EdgeS005G008082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G008082P08LogValue : QI := ⟨((316634712789 : Rat) / 1099511627776), ((316634716509 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G008082P08LogValue_exact : logI q11EdgeS005G008082P08LogArgument = q11EdgeS005G008082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G008082P08LogArgument q11EdgeS005G008082P08LogK q11EdgeS005G008082P08LogPositive q11EdgeS005G008082P08LogValue q11EdgeS005G008082P08LogK_exact q11EdgeS005G008082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P08LogArgument = N3.frac (8760507405692641388824780214474928006724481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (6568439143957869066222210014274762025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 6568439143957869066222210014274762025000000 < (8760507405692641388824780214474928006724481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G008082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082P08LogPositive.lo = N3.frac (316634712789) (1099511627776) := by simp only [q11EdgeS005G008082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G008082P08LogPositive.hi = N3.frac (316634716509) (1099511627776) := by simp only [q11EdgeS005G008082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G008082P08LogValue.lo = N3.frac (316634712789) (1099511627776) := by simp only [q11EdgeS005G008082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G008082P08LogValue.hi = N3.frac (316634716509) (1099511627776) := by simp only [q11EdgeS005G008082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (316634712789 : Int) * 1099511627776 = (316634712789 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G008082P08LogPositive.lo = q11EdgeS005G008082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (316634716509 : Int) * 1099511627776 = (316634716509 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G008082P08LogPositive.hi = q11EdgeS005G008082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G008082P08AtanMagnitude : Rat := ((392817863481977615809 : Rat) / 2933632821575000000000)
def q11EdgeS005G008082P08AtanReduced : Rat := ((392817863481977615809 : Rat) / 2933632821575000000000)
def q11EdgeS005G008082P08AtanRatio : Rat := ((-1362361367647089536764 : Rat) / 12127349149781977615809)
def q11EdgeS005G008082P08AtanDown : Rat := ((-30879216605 : Rat) / 274877906944)
def q11EdgeS005G008082P08AtanUp : Rat := ((-123516866419 : Rat) / 1099511627776)
def q11EdgeS005G008082P08AtanIndex : Nat := 1
theorem q11EdgeS005G008082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G008082P08AtanArgument = q11EdgeS005G008082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G008082P08AtanArgument = N3.frac (-392817863481977615809) (2933632821575000000000) := by simp only [q11EdgeS005G008082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-392817863481977615809 : Int) * 1 < (0 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G008082P08AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G008082P08AtanArgument) = N3.frac (392817863481977615809) (2933632821575000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-392817863481977615809) (2933632821575000000000))
  have hBridge8 : q11EdgeS005G008082P08AtanMagnitude = N3.frac (392817863481977615809) (2933632821575000000000) := by simp only [q11EdgeS005G008082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (392817863481977615809 : Int) * 2933632821575000000000 = (392817863481977615809 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G008082P08AtanArgument) = q11EdgeS005G008082P08AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G008082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G008082P08AtanMagnitude = q11EdgeS005G008082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G008082P08AtanMagnitude = N3.frac (392817863481977615809) (2933632821575000000000) := by simp only [q11EdgeS005G008082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (392817863481977615809 : Int) * 1 ≤ (1 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G008082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G008082P08AtanReduced = N3.frac (392817863481977615809) (2933632821575000000000) := by simp only [q11EdgeS005G008082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (392817863481977615809 : Int) * 2933632821575000000000 = (392817863481977615809 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G008082P08AtanMagnitude = q11EdgeS005G008082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G008082P08AtanIndex_exact : atIdx q11EdgeS005G008082P08AtanReduced = q11EdgeS005G008082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G008082P08AtanReduced = N3.frac (392817863481977615809) (2933632821575000000000) := by simp only [q11EdgeS005G008082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 2933632821575000000000 ≤ (392817863481977615809 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G008082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (392817863481977615809 : Int) * 8 < (3 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G008082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G008082P08AtanIndex]
theorem q11EdgeS005G008082P08AtanRatio_exact : (q11EdgeS005G008082P08AtanReduced - (q11EdgeS005G008082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G008082P08AtanReduced * ((q11EdgeS005G008082P08AtanIndex : Rat) / 4)) = q11EdgeS005G008082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G008082P08AtanReduced = N3.frac (392817863481977615809) (2933632821575000000000) := by simp only [q11EdgeS005G008082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G008082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G008082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G008082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G008082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((392817863481977615809 : Int) * 4 - (1 : Int) * 2933632821575000000000) * (2933632821575000000000 : Int) = (-340590341911772384191 : Int) * 2933632821575000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G008082P08AtanReduced - ((q11EdgeS005G008082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-340590341911772384191) (2933632821575000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11734531286300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (392817863481977615809 : Int) * (1 : Int) * (11734531286300000000000 : Int) = (392817863481977615809 : Int) * 2933632821575000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082P08AtanReduced * ((q11EdgeS005G008082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (392817863481977615809) (11734531286300000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11734531286300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11734531286300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 11734531286300000000000 + (392817863481977615809 : Int) * 1) * (11734531286300000000000 : Int) = (12127349149781977615809 : Int) * 1 * 11734531286300000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G008082P08AtanReduced * ((q11EdgeS005G008082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12127349149781977615809) (11734531286300000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (11734531286300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12127349149781977615809 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12127349149781977615809 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-340590341911772384191 : Int) * 11734531286300000000000 * (12127349149781977615809 : Int) = (-1362361367647089536764 : Int) * 2933632821575000000000 * (12127349149781977615809 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G008082P08AtanReduced - ((q11EdgeS005G008082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G008082P08AtanReduced * ((q11EdgeS005G008082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1362361367647089536764) (12127349149781977615809) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G008082P08AtanRatio = N3.frac (-1362361367647089536764) (12127349149781977615809) := by simp only [q11EdgeS005G008082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (12127349149781977615809 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (12127349149781977615809 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-1362361367647089536764 : Int) * 12127349149781977615809 = (-1362361367647089536764 : Int) * 12127349149781977615809 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G008082P08AtanReduced - ((q11EdgeS005G008082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G008082P08AtanReduced * ((q11EdgeS005G008082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G008082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G008082P08AtanDown_exact : rdn q11EdgeS005G008082P08AtanRatio = q11EdgeS005G008082P08AtanDown := by
  have hBridge1 : q11EdgeS005G008082P08AtanRatio = N3.frac (-1362361367647089536764) (12127349149781977615809) := by simp only [q11EdgeS005G008082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (12127349149781977615809 : Nat) := by decide +kernel
  have hInt3 : (-123516866420 : Int) * 12127349149781977615809 ≤ (-1362361367647089536764 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1362361367647089536764 : Int) * 1099511627776 < ((-123516866420 : Int)+1) * 12127349149781977615809 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G008082P08AtanRatio) = N3.frac (-123516866420) 1099511627776 := root129_rdn_cert (-123516866420 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G008082P08AtanDown = N3.frac (-30879216605) (274877906944) := by simp only [q11EdgeS005G008082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-123516866420 : Int) * 274877906944 = (-30879216605 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G008082P08AtanRatio) = q11EdgeS005G008082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G008082P08AtanUp_exact : rup q11EdgeS005G008082P08AtanRatio = q11EdgeS005G008082P08AtanUp := by
  have hBridge1 : q11EdgeS005G008082P08AtanRatio = N3.frac (-1362361367647089536764) (12127349149781977615809) := by simp only [q11EdgeS005G008082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (12127349149781977615809 : Nat) := by decide +kernel
  have hInt3 : ((-123516866419 : Int)-1) * 12127349149781977615809 < (-1362361367647089536764 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1362361367647089536764 : Int) * 1099511627776 ≤ (-123516866419 : Int) * 12127349149781977615809 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G008082P08AtanRatio) = N3.frac (-123516866419) 1099511627776 := root129_rup_cert (-123516866419 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G008082P08AtanUp = N3.frac (-123516866419) (1099511627776) := by simp only [q11EdgeS005G008082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-123516866419 : Int) * 1099511627776 = (-123516866419 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G008082P08AtanRatio) = q11EdgeS005G008082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G008082P08AtanH0 : Rat := ((1699474278924649758052315718250952018966844316325969739852692037433201042173441800284123191271763891816747330654897193 : Rat) / (693 * 2 ^ 380))
def q11EdgeS005G008082P08AtanH1 : Rat := ((7472385987532790781599800284879885906394879975796022926841736649241770533609869097145141654431 : Rat) / (693 * 2 ^ 304))
def q11EdgeS005G008082P08AtanH2 : Rat := ((296263447062347689274002749410686222393423960527815080406893765861827133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G008082P08AtanH3 : Rat := ((559699794711000961938033566639252309209266093679 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G008082P08AtanH4 : Rat := ((822554766821810988076271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G008082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G008082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G008082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G008082P08AtanP1 : Rat := ((953526018138507726025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G008082P08AtanP2 : Rat := ((909211867267077764936890827068616462300625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G008082P08AtanP3 : Rat := ((866957171439454071906720604203712694157717657997389708686265625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G008082P08AtanP4 : Rat := ((826666219579286235656245824632146932879530683528748638831001976632403091867875390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G008082P08AtanP5 : Rat := ((788247748685050097823119966683946262457731770160807978352226386406720468015297742928649371353527353515625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G008082P08AtanP6 : Rat := ((751614737110298959122482023131120093423471024799844706425200089323173799582921042701765328471294455902555057129335508056640625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G008082P08AtanH6_exact : hsum (-q11EdgeS005G008082P08AtanDown ^ 2) 6 0 = q11EdgeS005G008082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G008082P08AtanDown = N3.frac (-30879216605) (274877906944) := by simp only [q11EdgeS005G008082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30879216605 : Int) * (-30879216605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (953526018138507726025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G008082P08AtanDown * q11EdgeS005G008082P08AtanDown) = N3.frac (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P08AtanDown ^ 2) = (q11EdgeS005G008082P08AtanDown * q11EdgeS005G008082P08AtanDown) := pow_two q11EdgeS005G008082P08AtanDown
  have hBridge8 : (q11EdgeS005G008082P08AtanDown ^ 2) = N3.frac (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P08AtanDown ^ 2)) = N3.frac (-953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G008082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G008082P08AtanH5_exact : hsum (-q11EdgeS005G008082P08AtanDown ^ 2) 5 1 = q11EdgeS005G008082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G008082P08AtanDown = N3.frac (-30879216605) (274877906944) := by simp only [q11EdgeS005G008082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30879216605 : Int) * (-30879216605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (953526018138507726025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G008082P08AtanDown * q11EdgeS005G008082P08AtanDown) = N3.frac (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P08AtanDown ^ 2) = (q11EdgeS005G008082P08AtanDown * q11EdgeS005G008082P08AtanDown) := pow_two q11EdgeS005G008082P08AtanDown
  have hBridge8 : (q11EdgeS005G008082P08AtanDown ^ 2) = N3.frac (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P08AtanDown ^ 2)) = N3.frac (-953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-953526018138507726025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P08AtanDown ^ 2)) * q11EdgeS005G008082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G008082P08AtanDown ^ 2)) * q11EdgeS005G008082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G008082P08AtanDown ^ 2)) * q11EdgeS005G008082P08AtanH6)) = q11EdgeS005G008082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P08AtanDown ^ 2) 5 0 q11EdgeS005G008082P08AtanH6 q11EdgeS005G008082P08AtanH5 q11EdgeS005G008082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f184c18e912296fd : q11EdgeS005G008082P08AtanH4 = N3.frac (822554766821810988076271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G008082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P08AtanH4_exact : hsum (-q11EdgeS005G008082P08AtanDown ^ 2) 4 2 = q11EdgeS005G008082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G008082P08AtanDown = N3.frac (-30879216605) (274877906944) := by simp only [q11EdgeS005G008082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30879216605 : Int) * (-30879216605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (953526018138507726025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G008082P08AtanDown * q11EdgeS005G008082P08AtanDown) = N3.frac (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P08AtanDown ^ 2) = (q11EdgeS005G008082P08AtanDown * q11EdgeS005G008082P08AtanDown) := pow_two q11EdgeS005G008082P08AtanDown
  have hBridge8 : (q11EdgeS005G008082P08AtanDown ^ 2) = N3.frac (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P08AtanDown ^ 2)) = N3.frac (-953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P08AtanH4 = N3.frac (822554766821810988076271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f184c18e912296fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-953526018138507726025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-953526018138507726025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P08AtanDown ^ 2)) * q11EdgeS005G008082P08AtanH5) = N3.frac (-953526018138507726025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-953526018138507726025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (822554766821810988076271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G008082P08AtanDown ^ 2)) * q11EdgeS005G008082P08AtanH5)) = N3.frac (822554766821810988076271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (822554766821810988076271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (822554766821810988076271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G008082P08AtanDown ^ 2)) * q11EdgeS005G008082P08AtanH5)) = q11EdgeS005G008082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P08AtanDown ^ 2) 4 1 q11EdgeS005G008082P08AtanH5 q11EdgeS005G008082P08AtanH4 q11EdgeS005G008082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_678f3cec11b0ece5 : q11EdgeS005G008082P08AtanH3 = N3.frac (559699794711000961938033566639252309209266093679) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G008082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P08AtanH3_exact : hsum (-q11EdgeS005G008082P08AtanDown ^ 2) 3 3 = q11EdgeS005G008082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G008082P08AtanDown = N3.frac (-30879216605) (274877906944) := by simp only [q11EdgeS005G008082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30879216605 : Int) * (-30879216605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (953526018138507726025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G008082P08AtanDown * q11EdgeS005G008082P08AtanDown) = N3.frac (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P08AtanDown ^ 2) = (q11EdgeS005G008082P08AtanDown * q11EdgeS005G008082P08AtanDown) := pow_two q11EdgeS005G008082P08AtanDown
  have hBridge8 : (q11EdgeS005G008082P08AtanDown ^ 2) = N3.frac (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P08AtanDown ^ 2)) = N3.frac (-953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P08AtanH3 = N3.frac (559699794711000961938033566639252309209266093679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_678f3cec11b0ece5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P08AtanH4 = N3.frac (822554766821810988076271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f184c18e912296fd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-953526018138507726025 : Int) * (822554766821810988076271 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-784327371508450137292525323249680685471652775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P08AtanDown ^ 2)) * q11EdgeS005G008082P08AtanH4) = N3.frac (-784327371508450137292525323249680685471652775) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-784327371508450137292525323249680685471652775 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (559699794711000961938033566639252309209266093679 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G008082P08AtanDown ^ 2)) * q11EdgeS005G008082P08AtanH4)) = N3.frac (559699794711000961938033566639252309209266093679) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (559699794711000961938033566639252309209266093679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (559699794711000961938033566639252309209266093679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G008082P08AtanDown ^ 2)) * q11EdgeS005G008082P08AtanH4)) = q11EdgeS005G008082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P08AtanDown ^ 2) 3 2 q11EdgeS005G008082P08AtanH4 q11EdgeS005G008082P08AtanH3 q11EdgeS005G008082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1a3063e968010812 : q11EdgeS005G008082P08AtanH2 = N3.frac (296263447062347689274002749410686222393423960527815080406893765861827133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G008082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P08AtanH2_exact : hsum (-q11EdgeS005G008082P08AtanDown ^ 2) 2 4 = q11EdgeS005G008082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G008082P08AtanDown = N3.frac (-30879216605) (274877906944) := by simp only [q11EdgeS005G008082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30879216605 : Int) * (-30879216605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (953526018138507726025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G008082P08AtanDown * q11EdgeS005G008082P08AtanDown) = N3.frac (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P08AtanDown ^ 2) = (q11EdgeS005G008082P08AtanDown * q11EdgeS005G008082P08AtanDown) := pow_two q11EdgeS005G008082P08AtanDown
  have hBridge8 : (q11EdgeS005G008082P08AtanDown ^ 2) = N3.frac (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P08AtanDown ^ 2)) = N3.frac (-953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P08AtanH2 = N3.frac (296263447062347689274002749410686222393423960527815080406893765861827133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1a3063e968010812
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P08AtanH3 = N3.frac (559699794711000961938033566639252309209266093679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_678f3cec11b0ece5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-953526018138507726025 : Int) * (559699794711000961938033566639252309209266093679 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-533688316603720953853022774837488503172939365862957452716612916295975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P08AtanDown ^ 2)) * q11EdgeS005G008082P08AtanH3) = N3.frac (-533688316603720953853022774837488503172939365862957452716612916295975) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-533688316603720953853022774837488503172939365862957452716612916295975 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (296263447062347689274002749410686222393423960527815080406893765861827133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G008082P08AtanDown ^ 2)) * q11EdgeS005G008082P08AtanH3)) = N3.frac (296263447062347689274002749410686222393423960527815080406893765861827133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (296263447062347689274002749410686222393423960527815080406893765861827133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (296263447062347689274002749410686222393423960527815080406893765861827133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G008082P08AtanDown ^ 2)) * q11EdgeS005G008082P08AtanH3)) = q11EdgeS005G008082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P08AtanDown ^ 2) 2 3 q11EdgeS005G008082P08AtanH3 q11EdgeS005G008082P08AtanH2 q11EdgeS005G008082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cd08446e5ddd51eb : q11EdgeS005G008082P08AtanH1 = N3.frac (7472385987532790781599800284879885906394879975796022926841736649241770533609869097145141654431) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G008082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P08AtanH1_exact : hsum (-q11EdgeS005G008082P08AtanDown ^ 2) 1 5 = q11EdgeS005G008082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G008082P08AtanDown = N3.frac (-30879216605) (274877906944) := by simp only [q11EdgeS005G008082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30879216605 : Int) * (-30879216605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (953526018138507726025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G008082P08AtanDown * q11EdgeS005G008082P08AtanDown) = N3.frac (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P08AtanDown ^ 2) = (q11EdgeS005G008082P08AtanDown * q11EdgeS005G008082P08AtanDown) := pow_two q11EdgeS005G008082P08AtanDown
  have hBridge8 : (q11EdgeS005G008082P08AtanDown ^ 2) = N3.frac (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P08AtanDown ^ 2)) = N3.frac (-953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P08AtanH1 = N3.frac (7472385987532790781599800284879885906394879975796022926841736649241770533609869097145141654431) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_cd08446e5ddd51eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P08AtanH2 = N3.frac (296263447062347689274002749410686222393423960527815080406893765861827133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1a3063e968010812
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-953526018138507726025 : Int) * (296263447062347689274002749410686222393423960527815080406893765861827133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-56498980999469793248374979481175776851347207193277455509438451572022750315423368908695047265 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P08AtanDown ^ 2)) * q11EdgeS005G008082P08AtanH2) = N3.frac (-56498980999469793248374979481175776851347207193277455509438451572022750315423368908695047265) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-56498980999469793248374979481175776851347207193277455509438451572022750315423368908695047265 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7472385987532790781599800284879885906394879975796022926841736649241770533609869097145141654431 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G008082P08AtanDown ^ 2)) * q11EdgeS005G008082P08AtanH2)) = N3.frac (7472385987532790781599800284879885906394879975796022926841736649241770533609869097145141654431) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7472385987532790781599800284879885906394879975796022926841736649241770533609869097145141654431 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7472385987532790781599800284879885906394879975796022926841736649241770533609869097145141654431 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G008082P08AtanDown ^ 2)) * q11EdgeS005G008082P08AtanH2)) = q11EdgeS005G008082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P08AtanDown ^ 2) 1 4 q11EdgeS005G008082P08AtanH2 q11EdgeS005G008082P08AtanH1 q11EdgeS005G008082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a7dece92880af6f7 : q11EdgeS005G008082P08AtanH0 = N3.frac (1699474278924649758052315718250952018966844316325969739852692037433201042173441800284123191271763891816747330654897193) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G008082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P08AtanH0_exact : hsum (-q11EdgeS005G008082P08AtanDown ^ 2) 0 6 = q11EdgeS005G008082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G008082P08AtanDown = N3.frac (-30879216605) (274877906944) := by simp only [q11EdgeS005G008082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30879216605 : Int) * (-30879216605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (953526018138507726025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G008082P08AtanDown * q11EdgeS005G008082P08AtanDown) = N3.frac (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P08AtanDown ^ 2) = (q11EdgeS005G008082P08AtanDown * q11EdgeS005G008082P08AtanDown) := pow_two q11EdgeS005G008082P08AtanDown
  have hBridge8 : (q11EdgeS005G008082P08AtanDown ^ 2) = N3.frac (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P08AtanDown ^ 2)) = N3.frac (-953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P08AtanH0 = N3.frac (1699474278924649758052315718250952018966844316325969739852692037433201042173441800284123191271763891816747330654897193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a7dece92880af6f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P08AtanH1 = N3.frac (7472385987532790781599800284879885906394879975796022926841736649241770533609869097145141654431) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_cd08446e5ddd51eb
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-953526018138507726025 : Int) * (7472385987532790781599800284879885906394879975796022926841736649241770533609869097145141654431 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-7125114456686122829520206086518253965671890826064918952818420638191782054531134322757215892939016875689744175266775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P08AtanDown ^ 2)) * q11EdgeS005G008082P08AtanH1) = N3.frac (-7125114456686122829520206086518253965671890826064918952818420638191782054531134322757215892939016875689744175266775) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-7125114456686122829520206086518253965671890826064918952818420638191782054531134322757215892939016875689744175266775 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1699474278924649758052315718250952018966844316325969739852692037433201042173441800284123191271763891816747330654897193 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G008082P08AtanDown ^ 2)) * q11EdgeS005G008082P08AtanH1)) = N3.frac (1699474278924649758052315718250952018966844316325969739852692037433201042173441800284123191271763891816747330654897193) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1699474278924649758052315718250952018966844316325969739852692037433201042173441800284123191271763891816747330654897193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1699474278924649758052315718250952018966844316325969739852692037433201042173441800284123191271763891816747330654897193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G008082P08AtanDown ^ 2)) * q11EdgeS005G008082P08AtanH1)) = q11EdgeS005G008082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P08AtanDown ^ 2) 0 5 q11EdgeS005G008082P08AtanH1 q11EdgeS005G008082P08AtanH0 q11EdgeS005G008082P08AtanH1_exact hBridge33
theorem q11EdgeS005G008082P08AtanP0_exact : (q11EdgeS005G008082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G008082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G008082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G008082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e8313e5afe1d16f0 : q11EdgeS005G008082P08AtanP1 = N3.frac (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G008082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P08AtanP1_exact : (q11EdgeS005G008082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G008082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G008082P08AtanP1 = N3.frac (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e8313e5afe1d16f0
  have hBridge2 : q11EdgeS005G008082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P08AtanDown = N3.frac (-30879216605) (274877906944) := by simp only [q11EdgeS005G008082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30879216605 : Int) * (-30879216605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (953526018138507726025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G008082P08AtanDown * q11EdgeS005G008082P08AtanDown) = N3.frac (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P08AtanDown ^ 2) = (q11EdgeS005G008082P08AtanDown * q11EdgeS005G008082P08AtanDown) := pow_two q11EdgeS005G008082P08AtanDown
  have hBridge10 : (q11EdgeS005G008082P08AtanDown ^ 2) = N3.frac (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (953526018138507726025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (953526018138507726025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P08AtanP0 * (q11EdgeS005G008082P08AtanDown ^ 2)) = N3.frac (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (953526018138507726025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (953526018138507726025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P08AtanP0 * (q11EdgeS005G008082P08AtanDown ^ 2)) = q11EdgeS005G008082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P08AtanDown ^ 2) 0 q11EdgeS005G008082P08AtanP0 q11EdgeS005G008082P08AtanP1 q11EdgeS005G008082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5fae9adeaabfc8ec : q11EdgeS005G008082P08AtanP2 = N3.frac (909211867267077764936890827068616462300625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G008082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P08AtanP2_exact : (q11EdgeS005G008082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G008082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G008082P08AtanP2 = N3.frac (909211867267077764936890827068616462300625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5fae9adeaabfc8ec
  have hBridge2 : q11EdgeS005G008082P08AtanP1 = N3.frac (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e8313e5afe1d16f0
  have hBridge3 : q11EdgeS005G008082P08AtanDown = N3.frac (-30879216605) (274877906944) := by simp only [q11EdgeS005G008082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30879216605 : Int) * (-30879216605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (953526018138507726025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G008082P08AtanDown * q11EdgeS005G008082P08AtanDown) = N3.frac (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P08AtanDown ^ 2) = (q11EdgeS005G008082P08AtanDown * q11EdgeS005G008082P08AtanDown) := pow_two q11EdgeS005G008082P08AtanDown
  have hBridge10 : (q11EdgeS005G008082P08AtanDown ^ 2) = N3.frac (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (953526018138507726025 : Int) * (953526018138507726025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (909211867267077764936890827068616462300625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P08AtanP1 * (q11EdgeS005G008082P08AtanDown ^ 2)) = N3.frac (909211867267077764936890827068616462300625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (909211867267077764936890827068616462300625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (909211867267077764936890827068616462300625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P08AtanP1 * (q11EdgeS005G008082P08AtanDown ^ 2)) = q11EdgeS005G008082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P08AtanDown ^ 2) 1 q11EdgeS005G008082P08AtanP1 q11EdgeS005G008082P08AtanP2 q11EdgeS005G008082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_508060a3c2dd7aa0 : q11EdgeS005G008082P08AtanP3 = N3.frac (866957171439454071906720604203712694157717657997389708686265625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G008082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P08AtanP3_exact : (q11EdgeS005G008082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G008082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G008082P08AtanP3 = N3.frac (866957171439454071906720604203712694157717657997389708686265625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_508060a3c2dd7aa0
  have hBridge2 : q11EdgeS005G008082P08AtanP2 = N3.frac (909211867267077764936890827068616462300625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5fae9adeaabfc8ec
  have hBridge3 : q11EdgeS005G008082P08AtanDown = N3.frac (-30879216605) (274877906944) := by simp only [q11EdgeS005G008082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30879216605 : Int) * (-30879216605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (953526018138507726025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G008082P08AtanDown * q11EdgeS005G008082P08AtanDown) = N3.frac (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P08AtanDown ^ 2) = (q11EdgeS005G008082P08AtanDown * q11EdgeS005G008082P08AtanDown) := pow_two q11EdgeS005G008082P08AtanDown
  have hBridge10 : (q11EdgeS005G008082P08AtanDown ^ 2) = N3.frac (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (909211867267077764936890827068616462300625 : Int) * (953526018138507726025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (866957171439454071906720604203712694157717657997389708686265625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P08AtanP2 * (q11EdgeS005G008082P08AtanDown ^ 2)) = N3.frac (866957171439454071906720604203712694157717657997389708686265625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (866957171439454071906720604203712694157717657997389708686265625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (866957171439454071906720604203712694157717657997389708686265625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P08AtanP2 * (q11EdgeS005G008082P08AtanDown ^ 2)) = q11EdgeS005G008082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P08AtanDown ^ 2) 2 q11EdgeS005G008082P08AtanP2 q11EdgeS005G008082P08AtanP3 q11EdgeS005G008082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bd0950afecbfa3d6 : q11EdgeS005G008082P08AtanP4 = N3.frac (826666219579286235656245824632146932879530683528748638831001976632403091867875390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G008082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P08AtanP4_exact : (q11EdgeS005G008082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G008082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G008082P08AtanP4 = N3.frac (826666219579286235656245824632146932879530683528748638831001976632403091867875390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bd0950afecbfa3d6
  have hBridge2 : q11EdgeS005G008082P08AtanP3 = N3.frac (866957171439454071906720604203712694157717657997389708686265625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_508060a3c2dd7aa0
  have hBridge3 : q11EdgeS005G008082P08AtanDown = N3.frac (-30879216605) (274877906944) := by simp only [q11EdgeS005G008082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30879216605 : Int) * (-30879216605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (953526018138507726025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G008082P08AtanDown * q11EdgeS005G008082P08AtanDown) = N3.frac (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P08AtanDown ^ 2) = (q11EdgeS005G008082P08AtanDown * q11EdgeS005G008082P08AtanDown) := pow_two q11EdgeS005G008082P08AtanDown
  have hBridge10 : (q11EdgeS005G008082P08AtanDown ^ 2) = N3.frac (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (866957171439454071906720604203712694157717657997389708686265625 : Int) * (953526018138507726025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (826666219579286235656245824632146932879530683528748638831001976632403091867875390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P08AtanP3 * (q11EdgeS005G008082P08AtanDown ^ 2)) = N3.frac (826666219579286235656245824632146932879530683528748638831001976632403091867875390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (826666219579286235656245824632146932879530683528748638831001976632403091867875390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (826666219579286235656245824632146932879530683528748638831001976632403091867875390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P08AtanP3 * (q11EdgeS005G008082P08AtanDown ^ 2)) = q11EdgeS005G008082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P08AtanDown ^ 2) 3 q11EdgeS005G008082P08AtanP3 q11EdgeS005G008082P08AtanP4 q11EdgeS005G008082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_918f481cc634c355 : q11EdgeS005G008082P08AtanP5 = N3.frac (788247748685050097823119966683946262457731770160807978352226386406720468015297742928649371353527353515625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G008082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P08AtanP5_exact : (q11EdgeS005G008082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G008082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G008082P08AtanP5 = N3.frac (788247748685050097823119966683946262457731770160807978352226386406720468015297742928649371353527353515625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_918f481cc634c355
  have hBridge2 : q11EdgeS005G008082P08AtanP4 = N3.frac (826666219579286235656245824632146932879530683528748638831001976632403091867875390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bd0950afecbfa3d6
  have hBridge3 : q11EdgeS005G008082P08AtanDown = N3.frac (-30879216605) (274877906944) := by simp only [q11EdgeS005G008082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30879216605 : Int) * (-30879216605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (953526018138507726025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G008082P08AtanDown * q11EdgeS005G008082P08AtanDown) = N3.frac (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P08AtanDown ^ 2) = (q11EdgeS005G008082P08AtanDown * q11EdgeS005G008082P08AtanDown) := pow_two q11EdgeS005G008082P08AtanDown
  have hBridge10 : (q11EdgeS005G008082P08AtanDown ^ 2) = N3.frac (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (826666219579286235656245824632146932879530683528748638831001976632403091867875390625 : Int) * (953526018138507726025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (788247748685050097823119966683946262457731770160807978352226386406720468015297742928649371353527353515625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P08AtanP4 * (q11EdgeS005G008082P08AtanDown ^ 2)) = N3.frac (788247748685050097823119966683946262457731770160807978352226386406720468015297742928649371353527353515625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (788247748685050097823119966683946262457731770160807978352226386406720468015297742928649371353527353515625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (788247748685050097823119966683946262457731770160807978352226386406720468015297742928649371353527353515625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P08AtanP4 * (q11EdgeS005G008082P08AtanDown ^ 2)) = q11EdgeS005G008082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P08AtanDown ^ 2) 4 q11EdgeS005G008082P08AtanP4 q11EdgeS005G008082P08AtanP5 q11EdgeS005G008082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fe2fe44e0f816fb3 : q11EdgeS005G008082P08AtanP6 = N3.frac (751614737110298959122482023131120093423471024799844706425200089323173799582921042701765328471294455902555057129335508056640625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G008082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P08AtanP6_exact : (q11EdgeS005G008082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G008082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G008082P08AtanP6 = N3.frac (751614737110298959122482023131120093423471024799844706425200089323173799582921042701765328471294455902555057129335508056640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_fe2fe44e0f816fb3
  have hBridge2 : q11EdgeS005G008082P08AtanP5 = N3.frac (788247748685050097823119966683946262457731770160807978352226386406720468015297742928649371353527353515625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_918f481cc634c355
  have hBridge3 : q11EdgeS005G008082P08AtanDown = N3.frac (-30879216605) (274877906944) := by simp only [q11EdgeS005G008082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30879216605 : Int) * (-30879216605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (953526018138507726025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G008082P08AtanDown * q11EdgeS005G008082P08AtanDown) = N3.frac (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P08AtanDown ^ 2) = (q11EdgeS005G008082P08AtanDown * q11EdgeS005G008082P08AtanDown) := pow_two q11EdgeS005G008082P08AtanDown
  have hBridge10 : (q11EdgeS005G008082P08AtanDown ^ 2) = N3.frac (953526018138507726025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (788247748685050097823119966683946262457731770160807978352226386406720468015297742928649371353527353515625 : Int) * (953526018138507726025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (751614737110298959122482023131120093423471024799844706425200089323173799582921042701765328471294455902555057129335508056640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P08AtanP5 * (q11EdgeS005G008082P08AtanDown ^ 2)) = N3.frac (751614737110298959122482023131120093423471024799844706425200089323173799582921042701765328471294455902555057129335508056640625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (751614737110298959122482023131120093423471024799844706425200089323173799582921042701765328471294455902555057129335508056640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (751614737110298959122482023131120093423471024799844706425200089323173799582921042701765328471294455902555057129335508056640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P08AtanP5 * (q11EdgeS005G008082P08AtanDown ^ 2)) = q11EdgeS005G008082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P08AtanDown ^ 2) 5 q11EdgeS005G008082P08AtanP5 q11EdgeS005G008082P08AtanP6 q11EdgeS005G008082P08AtanP5_exact hBridge19
def q11EdgeS005G008082P08AtanSeries : QI := ⟨((-51547059108305075713952556732047903348209980407589455951842077075410925564551753721547521419170984224365343880102934800595459485289368330232471536500145 : Rat) / (9009 * 2 ^ 494)), ((-51547059107853829895513848565600158284272312819123978430559116253682413056607873017961963615866088724441675650536601431860304585176106446107179049321039 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS005G008082P08AtanShifted : QI := ⟨((29246532245676779036689453334899830808634025713626502662254570257974590402545369728974988500167941129436615348642160980246450750717546686619728560374940192237545121691 : Rat) / (4295825958251953125 * 2 ^ 494)), ((29246532245891949810844245126828601710685864779321536949280714441969634200972044846734632279528688005773260886374504927408144546352793454792281710044606385752867280997 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G008082P08AtanPositive : QI := ⟨((29246532245676779036689453334899830808634025713626502662254570257974590402545369728974988500167941129436615348642160980246450750717546686619728560374940192237545121691 : Rat) / (4295825958251953125 * 2 ^ 494)), ((29246532245891949810844245126828601710685864779321536949280714441969634200972044846734632279528688005773260886374504927408144546352793454792281710044606385752867280997 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G008082P08AtanValue : QI := ⟨((-73177854825 : Rat) / 549755813888), ((-9147231853 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_29ab797c97356eb6 : q11EdgeS005G008082P08AtanSeries.lo = N3.frac (-51547059108305075713952556732047903348209980407589455951842077075410925564551753721547521419170984224365343880102934800595459485289368330232471536500145) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G008082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_41504954059c53ee : q11EdgeS005G008082P08AtanSeries.hi = N3.frac (-51547059107853829895513848565600158284272312819123978430559116253682413056607873017961963615866088724441675650536601431860304585176106446107179049321039) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G008082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P08AtanSeries_exact : atser q11EdgeS005G008082P08AtanRatio = q11EdgeS005G008082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G008082P08AtanRatio q11EdgeS005G008082P08AtanDown q11EdgeS005G008082P08AtanUp q11EdgeS005G008082P08AtanH0 q11EdgeS005G008082P08AtanP6 q11EdgeS005G008082P08AtanSeries
    q11EdgeS005G008082P08AtanDown_exact q11EdgeS005G008082P08AtanUp_exact q11EdgeS005G008082P08AtanH0_exact q11EdgeS005G008082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P08AtanDown = N3.frac (-30879216605) (274877906944) := by simp only [q11EdgeS005G008082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G008082P08AtanUp = N3.frac (-123516866419) (1099511627776) := by simp only [q11EdgeS005G008082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G008082P08AtanH0 = N3.frac (1699474278924649758052315718250952018966844316325969739852692037433201042173441800284123191271763891816747330654897193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a7dece92880af6f7
  have hBridge7 : q11EdgeS005G008082P08AtanP6 = N3.frac (751614737110298959122482023131120093423471024799844706425200089323173799582921042701765328471294455902555057129335508056640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_fe2fe44e0f816fb3
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-30879216605 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G008082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-30879216605 : Int) * (1699474278924649758052315718250952018966844316325969739852692037433201042173441800284123191271763891816747330654897193 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (-52478434373540446352658299985717299141139253957142757383586778216258583199785449329334590565784642635827127789848126926653489765 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G008082P08AtanDown * q11EdgeS005G008082P08AtanH0) = N3.frac (-52478434373540446352658299985717299141139253957142757383586778216258583199785449329334590565784642635827127789848126926653489765) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G008082P08AtanDown) = N3.frac (30879216605) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-30879216605) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (30879216605 : Int) * (751614737110298959122482023131120093423471024799844706425200089323173799582921042701765328471294455902555057129335508056640625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (23209274270739053335049163117484477681091197765735731460066388788675631603381877536200265993744075028550618382034900652998728468017578125 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G008082P08AtanDown) * q11EdgeS005G008082P08AtanP6) = N3.frac (23209274270739053335049163117484477681091197765735731460066388788675631603381877536200265993744075028550618382034900652998728468017578125) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (23209274270739053335049163117484477681091197765735731460066388788675631603381877536200265993744075028550618382034900652998728468017578125 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (23209274270739053335049163117484477681091197765735731460066388788675631603381877536200265993744075028550618382034900652998728468017578125 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G008082P08AtanDown) * q11EdgeS005G008082P08AtanP6) / (13 : Rat)) = N3.frac (23209274270739053335049163117484477681091197765735731460066388788675631603381877536200265993744075028550618382034900652998728468017578125) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-52478434373540446352658299985717299141139253957142757383586778216258583199785449329334590565784642635827127789848126926653489765 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (23209274270739053335049163117484477681091197765735731460066388788675631603381877536200265993744075028550618382034900652998728468017578125 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (-51547059108305075713952556732047903348209980407589455951842077075410925564551753721547521419170984224365343880102934800595459485289368330232471536500145 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G008082P08AtanDown * q11EdgeS005G008082P08AtanH0) - (((-q11EdgeS005G008082P08AtanDown) * q11EdgeS005G008082P08AtanP6) / (13 : Rat))) = N3.frac (-51547059108305075713952556732047903348209980407589455951842077075410925564551753721547521419170984224365343880102934800595459485289368330232471536500145) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-52478434373540446352658299985717299141139253957142757383586778216258583199785449329334590565784642635827127789848126926653489765 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (23209274270739053335049163117484477681091197765735731460066388788675631603381877536200265993744075028550618382034900652998728468017578125 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (-51547059108272907659813312404125525208129146921523463551738767351607273549690649296145234136905810655698014592113363643517959112984312092575799173218895 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G008082P08AtanDown * q11EdgeS005G008082P08AtanH0) + (((-q11EdgeS005G008082P08AtanDown) * q11EdgeS005G008082P08AtanP6) / (13 : Rat))) = N3.frac (-51547059108272907659813312404125525208129146921523463551738767351607273549690649296145234136905810655698014592113363643517959112984312092575799173218895) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-123516866419 : Int) * 274877906944 - (-30879216605 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G008082P08AtanUp - q11EdgeS005G008082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-51547059108272907659813312404125525208129146921523463551738767351607273549690649296145234136905810655698014592113363643517959112984312092575799173218895 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (-51547059107853829895513848565600158284272312819123978430559116253682413056607873017961963615866088724441675650536601431860304585176106446107179049321039 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G008082P08AtanDown * q11EdgeS005G008082P08AtanH0) + (((-q11EdgeS005G008082P08AtanDown) * q11EdgeS005G008082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G008082P08AtanUp - q11EdgeS005G008082P08AtanDown)) = N3.frac (-51547059107853829895513848565600158284272312819123978430559116253682413056607873017961963615866088724441675650536601431860304585176106446107179049321039) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G008082P08AtanSeries.lo = N3.frac (-51547059108305075713952556732047903348209980407589455951842077075410925564551753721547521419170984224365343880102934800595459485289368330232471536500145) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_29ab797c97356eb6
  have hBridge53 : q11EdgeS005G008082P08AtanSeries.hi = N3.frac (-51547059107853829895513848565600158284272312819123978430559116253682413056607873017961963615866088724441675650536601431860304585176106446107179049321039) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_41504954059c53ee
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-51547059108305075713952556732047903348209980407589455951842077075410925564551753721547521419170984224365343880102934800595459485289368330232471536500145 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (-51547059108305075713952556732047903348209980407589455951842077075410925564551753721547521419170984224365343880102934800595459485289368330232471536500145 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G008082P08AtanDown * q11EdgeS005G008082P08AtanH0) - (((-q11EdgeS005G008082P08AtanDown) * q11EdgeS005G008082P08AtanP6) / (13 : Rat))) = q11EdgeS005G008082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-51547059107853829895513848565600158284272312819123978430559116253682413056607873017961963615866088724441675650536601431860304585176106446107179049321039 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (-51547059107853829895513848565600158284272312819123978430559116253682413056607873017961963615866088724441675650536601431860304585176106446107179049321039 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G008082P08AtanDown * q11EdgeS005G008082P08AtanH0) + (((-q11EdgeS005G008082P08AtanDown) * q11EdgeS005G008082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G008082P08AtanUp - q11EdgeS005G008082P08AtanDown)) = q11EdgeS005G008082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_08bed35a7b4f0f09 : q11EdgeS005G008082P08AtanShifted.lo = N3.frac (29246532245676779036689453334899830808634025713626502662254570257974590402545369728974988500167941129436615348642160980246450750717546686619728560374940192237545121691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G008082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d4d45240f4629c66 : q11EdgeS005G008082P08AtanShifted.hi = N3.frac (29246532245891949810844245126828601710685864779321536949280714441969634200972044846734632279528688005773260886374504927408144546352793454792281710044606385752867280997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G008082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P08AtanShifted_exact : atanS q11EdgeS005G008082P08AtanReduced = q11EdgeS005G008082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G008082P08AtanReduced q11EdgeS005G008082P08AtanRatio q11EdgeS005G008082P08AtanIndex q11EdgeS005G008082P08AtanSeries q11EdgeS005G008082P08AtanShifted
    q11EdgeS005G008082P08AtanIndex_exact q11EdgeS005G008082P08AtanRatio_exact q11EdgeS005G008082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G008082P08AtanSeries.lo = N3.frac (-51547059108305075713952556732047903348209980407589455951842077075410925564551753721547521419170984224365343880102934800595459485289368330232471536500145) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_29ab797c97356eb6
  have hBridge9 : q11EdgeS005G008082P08AtanSeries.hi = N3.frac (-51547059107853829895513848565600158284272312819123978430559116253682413056607873017961963615866088724441675650536601431860304585176106446107179049321039) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_41504954059c53ee
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (-51547059108305075713952556732047903348209980407589455951842077075410925564551753721547521419170984224365343880102934800595459485289368330232471536500145 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (29246532245676779036689453334899830808634025713626502662254570257974590402545369728974988500167941129436615348642160980246450750717546686619728560374940192237545121691 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G008082P08AtanSeries.lo) = N3.frac (29246532245676779036689453334899830808634025713626502662254570257974590402545369728974988500167941129436615348642160980246450750717546686619728560374940192237545121691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (-51547059107853829895513848565600158284272312819123978430559116253682413056607873017961963615866088724441675650536601431860304585176106446107179049321039 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (29246532245891949810844245126828601710685864779321536949280714441969634200972044846734632279528688005773260886374504927408144546352793454792281710044606385752867280997 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G008082P08AtanSeries.hi) = N3.frac (29246532245891949810844245126828601710685864779321536949280714441969634200972044846734632279528688005773260886374504927408144546352793454792281710044606385752867280997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G008082P08AtanShifted.lo = N3.frac (29246532245676779036689453334899830808634025713626502662254570257974590402545369728974988500167941129436615348642160980246450750717546686619728560374940192237545121691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_08bed35a7b4f0f09
  have hBridge21 : q11EdgeS005G008082P08AtanShifted.hi = N3.frac (29246532245891949810844245126828601710685864779321536949280714441969634200972044846734632279528688005773260886374504927408144546352793454792281710044606385752867280997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d4d45240f4629c66
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (29246532245676779036689453334899830808634025713626502662254570257974590402545369728974988500167941129436615348642160980246450750717546686619728560374940192237545121691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (29246532245676779036689453334899830808634025713626502662254570257974590402545369728974988500167941129436615348642160980246450750717546686619728560374940192237545121691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G008082P08AtanSeries.lo) = q11EdgeS005G008082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (29246532245891949810844245126828601710685864779321536949280714441969634200972044846734632279528688005773260886374504927408144546352793454792281710044606385752867280997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (29246532245891949810844245126828601710685864779321536949280714441969634200972044846734632279528688005773260886374504927408144546352793454792281710044606385752867280997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G008082P08AtanSeries.hi) = q11EdgeS005G008082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G008082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_fe1a860daae895fa : q11EdgeS005G008082P08AtanPositive.lo = N3.frac (29246532245676779036689453334899830808634025713626502662254570257974590402545369728974988500167941129436615348642160980246450750717546686619728560374940192237545121691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G008082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d438c430a6030d3 : q11EdgeS005G008082P08AtanPositive.hi = N3.frac (29246532245891949810844245126828601710685864779321536949280714441969634200972044846734632279528688005773260886374504927408144546352793454792281710044606385752867280997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G008082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P08AtanPositive_exact : atanP q11EdgeS005G008082P08AtanMagnitude = q11EdgeS005G008082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G008082P08AtanMagnitude q11EdgeS005G008082P08AtanReduced q11EdgeS005G008082P08AtanShifted q11EdgeS005G008082P08AtanPositive
    q11EdgeS005G008082P08AtanReduced_exact q11EdgeS005G008082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P08AtanMagnitude = N3.frac (392817863481977615809) (2933632821575000000000) := by simp only [q11EdgeS005G008082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (392817863481977615809 : Int) * 1 ≤ (1 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G008082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082P08AtanShifted.lo = N3.frac (29246532245676779036689453334899830808634025713626502662254570257974590402545369728974988500167941129436615348642160980246450750717546686619728560374940192237545121691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_08bed35a7b4f0f09
  have hBridge10 : q11EdgeS005G008082P08AtanShifted.hi = N3.frac (29246532245891949810844245126828601710685864779321536949280714441969634200972044846734632279528688005773260886374504927408144546352793454792281710044606385752867280997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d4d45240f4629c66
  have hBridge11 : q11EdgeS005G008082P08AtanPositive.lo = N3.frac (29246532245676779036689453334899830808634025713626502662254570257974590402545369728974988500167941129436615348642160980246450750717546686619728560374940192237545121691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fe1a860daae895fa
  have hBridge12 : q11EdgeS005G008082P08AtanPositive.hi = N3.frac (29246532245891949810844245126828601710685864779321536949280714441969634200972044846734632279528688005773260886374504927408144546352793454792281710044606385752867280997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1d438c430a6030d3
  have hInt13 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (29246532245676779036689453334899830808634025713626502662254570257974590402545369728974988500167941129436615348642160980246450750717546686619728560374940192237545121691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (29246532245676779036689453334899830808634025713626502662254570257974590402545369728974988500167941129436615348642160980246450750717546686619728560374940192237545121691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G008082P08AtanShifted.lo = q11EdgeS005G008082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (29246532245891949810844245126828601710685864779321536949280714441969634200972044846734632279528688005773260886374504927408144546352793454792281710044606385752867280997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (29246532245891949810844245126828601710685864779321536949280714441969634200972044846734632279528688005773260886374504927408144546352793454792281710044606385752867280997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G008082P08AtanShifted.hi = q11EdgeS005G008082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G008082P08AtanValue_exact : atanI q11EdgeS005G008082P08AtanArgument = q11EdgeS005G008082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G008082P08AtanArgument q11EdgeS005G008082P08AtanMagnitude q11EdgeS005G008082P08AtanPositive q11EdgeS005G008082P08AtanValue
    q11EdgeS005G008082P08AtanMagnitude_exact q11EdgeS005G008082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P08AtanArgument = N3.frac (-392817863481977615809) (2933632821575000000000) := by simp only [q11EdgeS005G008082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-392817863481977615809 : Int) * 1 < (0 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G008082P08AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082P08AtanPositive.lo = N3.frac (29246532245676779036689453334899830808634025713626502662254570257974590402545369728974988500167941129436615348642160980246450750717546686619728560374940192237545121691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fe1a860daae895fa
  have hBridge10 : q11EdgeS005G008082P08AtanPositive.hi = N3.frac (29246532245891949810844245126828601710685864779321536949280714441969634200972044846734632279528688005773260886374504927408144546352793454792281710044606385752867280997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1d438c430a6030d3
  have hBridge11 : (-q11EdgeS005G008082P08AtanPositive.hi) = N3.frac (-29246532245891949810844245126828601710685864779321536949280714441969634200972044846734632279528688005773260886374504927408144546352793454792281710044606385752867280997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (29246532245891949810844245126828601710685864779321536949280714441969634200972044846734632279528688005773260886374504927408144546352793454792281710044606385752867280997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-146355709650 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (-29246532245891949810844245126828601710685864779321536949280714441969634200972044846734632279528688005773260886374504927408144546352793454792281710044606385752867280997 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24468978234270842348169762821442115301729485422146873706747570086972788716093588589434501444936831901350239604179641501777233202168893657282578431660720611697337827328 rfl
  have hInt14 : (-29246532245891949810844245126828601710685864779321536949280714441969634200972044846734632279528688005773260886374504927408144546352793454792281710044606385752867280997 : Int) * 1099511627776 < ((-146355709650 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 195248464654766454624617810953609722577091769790890041122081688110409820620056946345439230449586599100047266821388735573731288773571013860876548096339279388302662172671 rfl
  have hBridge15 : (rdn (-q11EdgeS005G008082P08AtanPositive.hi)) = N3.frac (-146355709650) 1099511627776 := root129_rdn_cert (-146355709650 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G008082P08AtanPositive.lo) = N3.frac (-29246532245676779036689453334899830808634025713626502662254570257974590402545369728974988500167941129436615348642160980246450750717546686619728560374940192237545121691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (29246532245676779036689453334899830808634025713626502662254570257974590402545369728974988500167941129436615348642160980246450750717546686619728560374940192237545121691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-146355709648 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (-29246532245676779036689453334899830808634025713626502662254570257974590402545369728974988500167941129436615348642160980246450750717546686619728560374940192237545121691 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 41334303485990739109348982208391706879642379937357348891184165414117765887365471821408160270425911851569054326266144738458769259276208578293885026250403587280584310783 rfl
  have hInt19 : (-29246532245676779036689453334899830808634025713626502662254570257974590402545369728974988500167941129436615348642160980246450750717546686619728560374940192237545121691 : Int) * 1099511627776 ≤ (-146355709648 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 178383139403046557863438591566660130999178875275679565937645092783264843448785063113465571624097519149828452099302232337049752716463698939865241501749596412719415689216 rfl
  have hBridge20 : (rup (-q11EdgeS005G008082P08AtanPositive.lo)) = N3.frac (-146355709648) 1099511627776 := root129_rup_cert (-146355709648 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G008082P08AtanValue.lo = N3.frac (-73177854825) (549755813888) := by simp only [q11EdgeS005G008082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G008082P08AtanValue.hi = N3.frac (-9147231853) (68719476736) := by simp only [q11EdgeS005G008082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-146355709650 : Int) * 549755813888 = (-73177854825 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G008082P08AtanPositive.hi)) = q11EdgeS005G008082P08AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-146355709648 : Int) * 68719476736 = (-9147231853 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G008082P08AtanPositive.lo)) = q11EdgeS005G008082P08AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G008082P08 : EV := ⟨⟨((-23268980359 : Rat) / 1099511627776), ((-11634490035 : Rat) / 549755813888)⟩, ⟨((316634712789 : Rat) / 2199023255552), ((316634716509 : Rat) / 2199023255552)⟩, ⟨((-73177854825 : Rat) / 549755813888), ((-9147231853 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS005G008082P08AtU_exact : edge q11EdgeS005G008082P08U q11EdgeS005G008082Y = q11EdgeS005G008082P08 := by
  refine q11Edge082_exact q11EdgeS005G008082P08U q11EdgeS005G008082Y q11EdgeS005G008082P08LogArgument q11EdgeS005G008082P08AtanArgument q11EdgeS005G008082P08LogValue q11EdgeS005G008082P08AtanValue q11EdgeS005G008082P08
    q11EdgeS005G008082P08LogArgument_exact q11EdgeS005G008082P08AtanArgument_exact q11EdgeS005G008082P08LogValue_exact q11EdgeS005G008082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P08U = N3.frac (-392817863481977615809) (2562896631539764045000) := by simp only [q11EdgeS005G008082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-392817863481977615809 : Int) * 1 < (0 : Int) * 2562896631539764045000 := by decide +kernel
  have hBridge19 : q11EdgeS005G008082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (512579326307952809 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 512579326307952809 ≤ (586726564315000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G008082P08LogValue.lo = N3.frac (316634712789) (1099511627776) := by simp only [q11EdgeS005G008082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G008082P08LogValue.hi = N3.frac (316634716509) (1099511627776) := by simp only [q11EdgeS005G008082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (316634712789 : Int) * (2199023255552 : Int) = (316634712789 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P08LogValue.lo) = N3.frac (316634712789) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (316634716509 : Int) * (2199023255552 : Int) = (316634716509 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P08LogValue.hi) = N3.frac (316634716509) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G008082P08AtanValue.lo = N3.frac (-73177854825) (549755813888) := by simp only [q11EdgeS005G008082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G008082P08AtanValue.hi = N3.frac (-9147231853) (68719476736) := by simp only [q11EdgeS005G008082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((316634716509 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1882388539043 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1882388539043) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5635869294331826532777816227840000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-392817863481977615809 : Int) * (-1882388539043 : Int) * (5635869294331826532777816227840000 : Int) = (739435844149832465183131850530787 : Int) * 2562896631539764045000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P08LogValue.hi) - (1 : Rat))) = N3.frac (739435844149832465183131850530787) (5635869294331826532777816227840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (4403022886196739478732668928 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (586726564315000000 : Int) * (-73177854825 : Int) * (4403022886196739478732668928 : Int) = (-670865489772095243279296875 : Int) * 512579326307952809 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G008082Y * q11EdgeS005G008082P08AtanValue.lo) = N3.frac (-670865489772095243279296875) (4403022886196739478732668928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5635869294331826532777816227840000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (4403022886196739478732668928 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (5635869294331826532777816227840000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((739435844149832465183131850530787 : Int) * 4403022886196739478732668928 + (-670865489772095243279296875 : Int) * 5635869294331826532777816227840000) * (5635869294331826532777816227840000 : Int) = (-119271982758449446214368149469213 : Int) * 5635869294331826532777816227840000 * 4403022886196739478732668928 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P08AtanValue.lo)) = N3.frac (-119271982758449446214368149469213) (5635869294331826532777816227840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((316634712789 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1882388542763 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1882388542763) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (5635869294331826532777816227840000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-392817863481977615809 : Int) * (-1882388542763 : Int) * (5635869294331826532777816227840000 : Int) = (739435845611114917336088581340267 : Int) * 2562896631539764045000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P08LogValue.lo) - (1 : Rat))) = N3.frac (739435845611114917336088581340267) (5635869294331826532777816227840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (550377860774592434841583616 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (586726564315000000 : Int) * (-9147231853 : Int) * (550377860774592434841583616 : Int) = (-83858186220365955088984375 : Int) * 512579326307952809 * 68719476736 := by decide +kernel
  have hBridge72 : (q11EdgeS005G008082Y * q11EdgeS005G008082P08AtanValue.hi) = N3.frac (-83858186220365955088984375) (550377860774592434841583616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5635869294331826532777816227840000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (550377860774592434841583616 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (5635869294331826532777816227840000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((739435845611114917336088581340267 : Int) * 550377860774592434841583616 + (-83858186220365955088984375 : Int) * 5635869294331826532777816227840000) * (5635869294331826532777816227840000 : Int) = (-119271981285432462775111418659733 : Int) * 5635869294331826532777816227840000 * 550377860774592434841583616 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P08AtanValue.hi)) = N3.frac (-119271981285432462775111418659733) (5635869294331826532777816227840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5635869294331826532777816227840000 : Nat) := by decide +kernel
  have hInt79 : (-23268980359 : Int) * 5635869294331826532777816227840000 ≤ (-119271982758449446214368149469213 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-119271982758449446214368149469213 : Int) * 1099511627776 < ((-23268980359 : Int)+1) * 5635869294331826532777816227840000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P08AtanValue.lo))) = N3.frac (-23268980359) 1099511627776 := root129_rdn_cert (-23268980359 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5635869294331826532777816227840000 : Nat) := by decide +kernel
  have hInt83 : ((-23268980070 : Int)-1) * 5635869294331826532777816227840000 < (-119271981285432462775111418659733 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-119271981285432462775111418659733 : Int) * 1099511627776 ≤ (-23268980070 : Int) * 5635869294331826532777816227840000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P08AtanValue.hi))) = N3.frac (-23268980070) 1099511627776 := root129_rup_cert (-23268980070 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G008082P08.g.lo = N3.frac (-23268980359) (1099511627776) := by simp only [q11EdgeS005G008082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-23268980359 : Int) * 1099511627776 = (-23268980359 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P08AtanValue.lo))) = q11EdgeS005G008082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G008082P08.g.hi = N3.frac (-11634490035) (549755813888) := by simp only [q11EdgeS005G008082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-23268980070 : Int) * 549755813888 = (-11634490035 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P08AtanValue.hi))) = q11EdgeS005G008082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G008082P08.l.lo = N3.frac (316634712789) (2199023255552) := by simp only [q11EdgeS005G008082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (316634712789 : Int) * 2199023255552 = (316634712789 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P08LogValue.lo) = q11EdgeS005G008082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G008082P08.l.hi = N3.frac (316634716509) (2199023255552) := by simp only [q11EdgeS005G008082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (316634716509 : Int) * 2199023255552 = (316634716509 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P08LogValue.hi) = q11EdgeS005G008082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G008082P08.a.lo = N3.frac (-73177854825) (549755813888) := by simp only [q11EdgeS005G008082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-73177854825 : Int) * 549755813888 = (-73177854825 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G008082P08AtanValue.lo = q11EdgeS005G008082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G008082P08.a.hi = N3.frac (-9147231853) (68719476736) := by simp only [q11EdgeS005G008082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-9147231853 : Int) * 68719476736 = (-9147231853 : Int) * 68719476736 := by decide +kernel
  have hBridge115 : q11EdgeS005G008082P08AtanValue.hi = q11EdgeS005G008082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G008082P08_exact : edge (q11EdgeS005G008082X - pinnedEdge 8) q11EdgeS005G008082Y = q11EdgeS005G008082P08 := by
  rw [q11EdgeS005G008082P08U_exact]
  exact q11EdgeS005G008082P08AtU_exact

end Li2Lean.P0.Q11Data
end
