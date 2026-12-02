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

def q11EdgeS005G008082P06U : Rat := ((247906294402963395441 : Rat) / 2562896631539764045000)
def q11EdgeS005G008082P06LogArgument : Rat := ((8667659062626704545605874109373339739584481 : Rat) / 6568439143957869066222210014274762025000000)
def q11EdgeS005G008082P06AtanArgument : Rat := ((247906294402963395441 : Rat) / 2933632821575000000000)
theorem q11EdgeS005G008082P06U_exact : q11EdgeS005G008082X - pinnedEdge 6 = q11EdgeS005G008082P06U := by
  have hBridge1 : q11EdgeS005G008082X = N3.frac (2810802925942727440441) (2562896631539764045000) := by simp only [q11EdgeS005G008082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((2810802925942727440441 : Int) * 32 - (32 : Int) * 2562896631539764045000) * (2562896631539764045000 : Int) = (247906294402963395441 : Int) * 2562896631539764045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G008082X - pinnedEdge 6) = N3.frac (247906294402963395441) (2562896631539764045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G008082P06U = N3.frac (247906294402963395441) (2562896631539764045000) := by simp only [q11EdgeS005G008082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (247906294402963395441 : Int) * 2562896631539764045000 = (247906294402963395441 : Int) * 2562896631539764045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G008082X - pinnedEdge 6) = q11EdgeS005G008082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G008082P06LogArgument_exact : q11EdgeS005G008082P06U ^ 2 + q11EdgeS005G008082Y ^ 2 = q11EdgeS005G008082P06LogArgument := by
  have hBridge1 : q11EdgeS005G008082P06U = N3.frac (247906294402963395441) (2562896631539764045000) := by simp only [q11EdgeS005G008082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (247906294402963395441 : Int) * (247906294402963395441 : Int) * (6568439143957869066222210014274762025000000 : Int) = (61457530804608760125249109373339739584481 : Int) * 2562896631539764045000 * 2562896631539764045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P06U * q11EdgeS005G008082P06U) = N3.frac (61457530804608760125249109373339739584481) (6568439143957869066222210014274762025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P06U ^ 2) = (q11EdgeS005G008082P06U * q11EdgeS005G008082P06U) := pow_two q11EdgeS005G008082P06U
  have hBridge8 : (q11EdgeS005G008082P06U ^ 2) = N3.frac (61457530804608760125249109373339739584481) (6568439143957869066222210014274762025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((61457530804608760125249109373339739584481 : Int) * 262737565758314762648888400570990481 + (344248061272883831419225000000000000 : Int) * 6568439143957869066222210014274762025000000) * (6568439143957869066222210014274762025000000 : Int) = (8667659062626704545605874109373339739584481 : Int) * 6568439143957869066222210014274762025000000 * 262737565758314762648888400570990481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G008082P06U ^ 2) + (q11EdgeS005G008082Y ^ 2)) = N3.frac (8667659062626704545605874109373339739584481) (6568439143957869066222210014274762025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G008082P06LogArgument = N3.frac (8667659062626704545605874109373339739584481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8667659062626704545605874109373339739584481 : Int) * 6568439143957869066222210014274762025000000 = (8667659062626704545605874109373339739584481 : Int) * 6568439143957869066222210014274762025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G008082P06U ^ 2) + (q11EdgeS005G008082Y ^ 2)) = q11EdgeS005G008082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G008082P06AtanArgument_exact : q11EdgeS005G008082P06U / q11EdgeS005G008082Y = q11EdgeS005G008082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G008082P06U = N3.frac (247906294402963395441) (2562896631539764045000) := by simp only [q11EdgeS005G008082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082Y = N3.frac (586726564315000000) (512579326307952809) := by simp only [q11EdgeS005G008082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (586726564315000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (247906294402963395441 : Int) * 512579326307952809 * (2933632821575000000000 : Int) = (247906294402963395441 : Int) * 2562896631539764045000 * (586726564315000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P06U / q11EdgeS005G008082Y) = N3.frac (247906294402963395441) (2933632821575000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G008082P06AtanArgument = N3.frac (247906294402963395441) (2933632821575000000000) := by simp only [q11EdgeS005G008082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (247906294402963395441 : Int) * 2933632821575000000000 = (247906294402963395441 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G008082P06U / q11EdgeS005G008082Y) = q11EdgeS005G008082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G008082P06LogK : Int := 0
def q11EdgeS005G008082P06LogDown : Rat := ((1450906633385 : Rat) / 1099511627776)
def q11EdgeS005G008082P06LogUp : Rat := ((725453316693 : Rat) / 549755813888)
def q11EdgeS005G008082P06LogY : Rat := ((351395005609 : Rat) / 2550418261161)
theorem q11EdgeS005G008082P06LogK_exact : logRed q11EdgeS005G008082P06LogArgument = q11EdgeS005G008082P06LogK := by
  have hBridge1 : q11EdgeS005G008082P06LogArgument = N3.frac (8667659062626704545605874109373339739584481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (6568439143957869066222210014274762025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (1513051362352544930862177530930827474253921 : Int) * 8667659062626704545605874109373339739584481 + (-1996610315736653939571548585525393413174561 : Int) * 6568439143957869066222210014274762025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G008082P06LogArgument.num = (8667659062626704545605874109373339739584481 : Int) ∧ q11EdgeS005G008082P06LogArgument.den = (6568439143957869066222210014274762025000000 : Nat) := N3.canonical hInt2 (1513051362352544930862177530930827474253921) (-1996610315736653939571548585525393413174561) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 8667659062626704545605874109373339739584481 := by decide +kernel
  have hInt6 : (8667659062626704545605874109373339739584481 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 8667659062626704545605874109373339739584481 = 142 := N3.log2 hInt5 hInt6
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
  have hInt21 : (8667659062626704545605874109373339739584481 : Int) * 1 * (6568439143957869066222210014274762025000000 : Int) = (8667659062626704545605874109373339739584481 : Int) * 6568439143957869066222210014274762025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082P06LogArgument / pow2z (0 : Int)) = N3.frac (8667659062626704545605874109373339739584481) (6568439143957869066222210014274762025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6568439143957869066222210014274762025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (8667659062626704545605874109373339739584481 : Int) * 3 ≤ (4 : Int) * 6568439143957869066222210014274762025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G008082P06LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (6568439143957869066222210014274762025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 6568439143957869066222210014274762025000000 ≤ (8667659062626704545605874109373339739584481 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G008082P06LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 142 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G008082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G008082P06LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8667659062626704545605874109373339739584481 : Int) - (Nat.log2 6568439143957869066222210014274762025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G008082P06LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G008082P06LogDown_exact : rdn (q11EdgeS005G008082P06LogArgument / pow2z q11EdgeS005G008082P06LogK) = q11EdgeS005G008082P06LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G008082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G008082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G008082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P06LogArgument = N3.frac (8667659062626704545605874109373339739584481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8667659062626704545605874109373339739584481 : Int) * 1 * (6568439143957869066222210014274762025000000 : Int) = (8667659062626704545605874109373339739584481 : Int) * 6568439143957869066222210014274762025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P06LogArgument / pow2z q11EdgeS005G008082P06LogK) = N3.frac (8667659062626704545605874109373339739584481) (6568439143957869066222210014274762025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6568439143957869066222210014274762025000000 : Nat) := by decide +kernel
  have hInt17 : (1450906633385 : Int) * 6568439143957869066222210014274762025000000 ≤ (8667659062626704545605874109373339739584481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (8667659062626704545605874109373339739584481 : Int) * 1099511627776 < ((1450906633385 : Int)+1) * 6568439143957869066222210014274762025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G008082P06LogArgument / pow2z q11EdgeS005G008082P06LogK)) = N3.frac (1450906633385) 1099511627776 := root129_rdn_cert (1450906633385 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G008082P06LogDown = N3.frac (1450906633385) (1099511627776) := by simp only [q11EdgeS005G008082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1450906633385 : Int) * 1099511627776 = (1450906633385 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G008082P06LogArgument / pow2z q11EdgeS005G008082P06LogK)) = q11EdgeS005G008082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G008082P06LogUp_exact : rup (q11EdgeS005G008082P06LogArgument / pow2z q11EdgeS005G008082P06LogK) = q11EdgeS005G008082P06LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G008082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G008082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G008082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P06LogArgument = N3.frac (8667659062626704545605874109373339739584481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8667659062626704545605874109373339739584481 : Int) * 1 * (6568439143957869066222210014274762025000000 : Int) = (8667659062626704545605874109373339739584481 : Int) * 6568439143957869066222210014274762025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P06LogArgument / pow2z q11EdgeS005G008082P06LogK) = N3.frac (8667659062626704545605874109373339739584481) (6568439143957869066222210014274762025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6568439143957869066222210014274762025000000 : Nat) := by decide +kernel
  have hInt17 : ((1450906633386 : Int)-1) * 6568439143957869066222210014274762025000000 < (8667659062626704545605874109373339739584481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (8667659062626704545605874109373339739584481 : Int) * 1099511627776 ≤ (1450906633386 : Int) * 6568439143957869066222210014274762025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G008082P06LogArgument / pow2z q11EdgeS005G008082P06LogK)) = N3.frac (1450906633386) 1099511627776 := root129_rup_cert (1450906633386 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G008082P06LogUp = N3.frac (725453316693) (549755813888) := by simp only [q11EdgeS005G008082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1450906633386 : Int) * 549755813888 = (725453316693 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G008082P06LogArgument / pow2z q11EdgeS005G008082P06LogK)) = q11EdgeS005G008082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G008082P06LogY_exact : logCoordinate q11EdgeS005G008082P06LogDown = q11EdgeS005G008082P06LogY := by
  have hBridge1 : q11EdgeS005G008082P06LogDown = N3.frac (1450906633385) (1099511627776) := by simp only [q11EdgeS005G008082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1450906633385 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (351395005609 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G008082P06LogDown - (1 : Rat)) = N3.frac (351395005609) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1450906633385 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2550418261161 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G008082P06LogDown + (1 : Rat)) = N3.frac (2550418261161) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2550418261161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2550418261161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (351395005609 : Int) * 1099511627776 * (2550418261161 : Int) = (351395005609 : Int) * 1099511627776 * (2550418261161 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G008082P06LogDown - (1 : Rat)) / (q11EdgeS005G008082P06LogDown + (1 : Rat))) = N3.frac (351395005609) (2550418261161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G008082P06LogDown = ((q11EdgeS005G008082P06LogDown - (1 : Rat)) / (q11EdgeS005G008082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G008082P06LogDown = N3.frac (351395005609) (2550418261161) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G008082P06LogY = N3.frac (351395005609) (2550418261161) := by simp only [q11EdgeS005G008082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2550418261161 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2550418261161 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (351395005609 : Int) * 2550418261161 = (351395005609 : Int) * 2550418261161 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G008082P06LogDown = q11EdgeS005G008082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G008082P06LogH0 : Rat := ((1503919301728989714568969831687646139406066157533815069461093874349150724227561276127237285965539921403839899250821977759894084 : Rat) / 1494354266394149371900081315145524235566565336482350948087938155766809264963372716266060561562320673435682125819463327753728795)
def q11EdgeS005G008082P06LogH1 : Rat := ((77463195702574560921702525368060077148922068350269785859123564503691590570166276533039859683199404569 : Rat) / 229736896131769712635240236331734856214699814132637363591995282764002349854595909423094643827643900395)
def q11EdgeS005G008082P06LogH2 : Rat := ((7161009273720779195010773304528198076792311782770230268072933473467028849184 : Rat) / 35318961929699874053742830554459201258312079529326471186312776261418484439995)
def q11EdgeS005G008082P06LogH3 : Rat := ((157463732022593322029568018951546432603800308592477 : Rat) / 1085963197723454711147167829584317651131671418397519)
def q11EdgeS005G008082P06LogH4 : Rat := ((2691195275007445521662780 : Rat) / 23850322125166162270582377)
def q11EdgeS005G008082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G008082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G008082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G008082P06LogP1 : Rat := ((123478449966949141460881 : Rat) / 6504633306863498801067921)
def q11EdgeS005G008082P06LogP2 : Rat := ((15246927606240362433933002279072855318853296161 : Rat) / 42310254456757975758980564788999389005130055262241)
def q11EdgeS005G008082P06LogP3 : Rat := ((1882666987576846233310236028445231616987421218861786749105973688977841 : Rat) / 275212690361297719899294783541240529285548671657089385867372282556507670961)
def q11EdgeS005G008082P06LogP4 : Rat := ((232468801429934468494814661306159864577991993232637721400715141293235117289043782734377337921 : Rat) / 1790157632195608150404469374013518360114544006228343092924638566992226102763085008491646575280342081)
def q11EdgeS005G008082P06LogP5 : Rat := ((28704887266242798300494238589727161702696385838594551925200798843374654811254531793176521184922550231980237739368401 : Rat) / 11644318958915449651169464793341747290129080544018319076009907707273838428286021165709562817368732520278042538852960995483601)
def q11EdgeS005G008082P06LogP6 : Rat := ((3544434986111676889389713776747868263536964449517631294707738287771000681957482712690066552964905376269660313279407879613390179051389021281 : Rat) / 75742024935903534899238935367134333816228255132278182338634294782519759322405233171573817566094297485034117600976068728377879303596193842436642663521)
theorem q11EdgeS005G008082P06LogH6_exact : hsum (q11EdgeS005G008082P06LogY ^ 2) 6 0 = q11EdgeS005G008082P06LogH6 := by
  have hBridge1 : q11EdgeS005G008082P06LogY = N3.frac (351395005609) (2550418261161) := by simp only [q11EdgeS005G008082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2550418261161 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2550418261161 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6504633306863498801067921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (351395005609 : Int) * (351395005609 : Int) * (6504633306863498801067921 : Int) = (123478449966949141460881 : Int) * 2550418261161 * 2550418261161 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogY) = N3.frac (123478449966949141460881) (6504633306863498801067921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P06LogY ^ 2) = (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogY) := pow_two q11EdgeS005G008082P06LogY
  have hBridge8 : (q11EdgeS005G008082P06LogY ^ 2) = N3.frac (123478449966949141460881) (6504633306863498801067921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G008082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G008082P06LogH5_exact : hsum (q11EdgeS005G008082P06LogY ^ 2) 5 1 = q11EdgeS005G008082P06LogH5 := by
  have hBridge1 : q11EdgeS005G008082P06LogY = N3.frac (351395005609) (2550418261161) := by simp only [q11EdgeS005G008082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2550418261161 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2550418261161 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6504633306863498801067921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (351395005609 : Int) * (351395005609 : Int) * (6504633306863498801067921 : Int) = (123478449966949141460881 : Int) * 2550418261161 * 2550418261161 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogY) = N3.frac (123478449966949141460881) (6504633306863498801067921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P06LogY ^ 2) = (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogY) := pow_two q11EdgeS005G008082P06LogY
  have hBridge8 : (q11EdgeS005G008082P06LogY ^ 2) = N3.frac (123478449966949141460881) (6504633306863498801067921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6504633306863498801067921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (123478449966949141460881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6504633306863498801067921 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P06LogY ^ 2) * q11EdgeS005G008082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G008082P06LogY ^ 2) * q11EdgeS005G008082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G008082P06LogY ^ 2) * q11EdgeS005G008082P06LogH6)) = q11EdgeS005G008082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P06LogY ^ 2) 5 0 q11EdgeS005G008082P06LogH6 q11EdgeS005G008082P06LogH5 q11EdgeS005G008082P06LogH6_exact hBridge32
theorem q11EdgeS005G008082P06LogH4_exact : hsum (q11EdgeS005G008082P06LogY ^ 2) 4 2 = q11EdgeS005G008082P06LogH4 := by
  have hBridge1 : q11EdgeS005G008082P06LogY = N3.frac (351395005609) (2550418261161) := by simp only [q11EdgeS005G008082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2550418261161 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2550418261161 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6504633306863498801067921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (351395005609 : Int) * (351395005609 : Int) * (6504633306863498801067921 : Int) = (123478449966949141460881 : Int) * 2550418261161 * 2550418261161 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogY) = N3.frac (123478449966949141460881) (6504633306863498801067921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P06LogY ^ 2) = (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogY) := pow_two q11EdgeS005G008082P06LogY
  have hBridge8 : (q11EdgeS005G008082P06LogY ^ 2) = N3.frac (123478449966949141460881) (6504633306863498801067921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P06LogH4 = N3.frac (2691195275007445521662780) (23850322125166162270582377) := by simp only [q11EdgeS005G008082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6504633306863498801067921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (71550966375498486811747131 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (123478449966949141460881 : Int) * (1 : Int) * (71550966375498486811747131 : Int) = (123478449966949141460881 : Int) * 6504633306863498801067921 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P06LogY ^ 2) * q11EdgeS005G008082P06LogH5) = N3.frac (123478449966949141460881) (71550966375498486811747131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (71550966375498486811747131 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (23850322125166162270582377 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 71550966375498486811747131 + (123478449966949141460881 : Int) * 9) * (23850322125166162270582377 : Int) = (2691195275007445521662780 : Int) * 9 * 71550966375498486811747131 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G008082P06LogY ^ 2) * q11EdgeS005G008082P06LogH5)) = N3.frac (2691195275007445521662780) (23850322125166162270582377) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23850322125166162270582377 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (23850322125166162270582377 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2691195275007445521662780 : Int) * 23850322125166162270582377 = (2691195275007445521662780 : Int) * 23850322125166162270582377 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G008082P06LogY ^ 2) * q11EdgeS005G008082P06LogH5)) = q11EdgeS005G008082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P06LogY ^ 2) 4 1 q11EdgeS005G008082P06LogH5 q11EdgeS005G008082P06LogH4 q11EdgeS005G008082P06LogH5_exact hBridge32
theorem q11EdgeS005G008082P06LogH3_exact : hsum (q11EdgeS005G008082P06LogY ^ 2) 3 3 = q11EdgeS005G008082P06LogH3 := by
  have hBridge1 : q11EdgeS005G008082P06LogY = N3.frac (351395005609) (2550418261161) := by simp only [q11EdgeS005G008082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2550418261161 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2550418261161 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6504633306863498801067921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (351395005609 : Int) * (351395005609 : Int) * (6504633306863498801067921 : Int) = (123478449966949141460881 : Int) * 2550418261161 * 2550418261161 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogY) = N3.frac (123478449966949141460881) (6504633306863498801067921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P06LogY ^ 2) = (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogY) := pow_two q11EdgeS005G008082P06LogY
  have hBridge8 : (q11EdgeS005G008082P06LogY ^ 2) = N3.frac (123478449966949141460881) (6504633306863498801067921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P06LogH3 = N3.frac (157463732022593322029568018951546432603800308592477) (1085963197723454711147167829584317651131671418397519) := by simp only [q11EdgeS005G008082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P06LogH4 = N3.frac (2691195275007445521662780) (23850322125166162270582377) := by simp only [q11EdgeS005G008082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6504633306863498801067921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (23850322125166162270582377 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (155137599674779244449595404226331093018810202628217 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (123478449966949141460881 : Int) * (2691195275007445521662780 : Int) * (155137599674779244449595404226331093018810202628217 : Int) = (332304621116296797138944960745048512141443709180 : Int) * 6504633306863498801067921 * 23850322125166162270582377 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P06LogY ^ 2) * q11EdgeS005G008082P06LogH4) = N3.frac (332304621116296797138944960745048512141443709180) (155137599674779244449595404226331093018810202628217) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (155137599674779244449595404226331093018810202628217 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1085963197723454711147167829584317651131671418397519 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 155137599674779244449595404226331093018810202628217 + (332304621116296797138944960745048512141443709180 : Int) * 7) * (1085963197723454711147167829584317651131671418397519 : Int) = (157463732022593322029568018951546432603800308592477 : Int) * 7 * 155137599674779244449595404226331093018810202628217 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G008082P06LogY ^ 2) * q11EdgeS005G008082P06LogH4)) = N3.frac (157463732022593322029568018951546432603800308592477) (1085963197723454711147167829584317651131671418397519) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1085963197723454711147167829584317651131671418397519 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1085963197723454711147167829584317651131671418397519 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (157463732022593322029568018951546432603800308592477 : Int) * 1085963197723454711147167829584317651131671418397519 = (157463732022593322029568018951546432603800308592477 : Int) * 1085963197723454711147167829584317651131671418397519 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G008082P06LogY ^ 2) * q11EdgeS005G008082P06LogH4)) = q11EdgeS005G008082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P06LogY ^ 2) 3 2 q11EdgeS005G008082P06LogH4 q11EdgeS005G008082P06LogH3 q11EdgeS005G008082P06LogH4_exact hBridge32
theorem q11EdgeS005G008082P06LogH2_exact : hsum (q11EdgeS005G008082P06LogY ^ 2) 2 4 = q11EdgeS005G008082P06LogH2 := by
  have hBridge1 : q11EdgeS005G008082P06LogY = N3.frac (351395005609) (2550418261161) := by simp only [q11EdgeS005G008082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2550418261161 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2550418261161 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6504633306863498801067921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (351395005609 : Int) * (351395005609 : Int) * (6504633306863498801067921 : Int) = (123478449966949141460881 : Int) * 2550418261161 * 2550418261161 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogY) = N3.frac (123478449966949141460881) (6504633306863498801067921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P06LogY ^ 2) = (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogY) := pow_two q11EdgeS005G008082P06LogY
  have hBridge8 : (q11EdgeS005G008082P06LogY ^ 2) = N3.frac (123478449966949141460881) (6504633306863498801067921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P06LogH2 = N3.frac (7161009273720779195010773304528198076792311782770230268072933473467028849184) (35318961929699874053742830554459201258312079529326471186312776261418484439995) := by simp only [q11EdgeS005G008082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P06LogH3 = N3.frac (157463732022593322029568018951546432603800308592477) (1085963197723454711147167829584317651131671418397519) := by simp only [q11EdgeS005G008082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6504633306863498801067921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1085963197723454711147167829584317651131671418397519 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7063792385939974810748566110891840251662415905865294237262555252283696887999 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (123478449966949141460881 : Int) * (157463732022593322029568018951546432603800308592477 : Int) * (7063792385939974810748566110891840251662415905865294237262555252283696887999 : Int) = (19443377556160876852441438727271565025979175380987206162075644236666392237 : Int) * 6504633306863498801067921 * 1085963197723454711147167829584317651131671418397519 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P06LogY ^ 2) * q11EdgeS005G008082P06LogH3) = N3.frac (19443377556160876852441438727271565025979175380987206162075644236666392237) (7063792385939974810748566110891840251662415905865294237262555252283696887999) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7063792385939974810748566110891840251662415905865294237262555252283696887999 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (35318961929699874053742830554459201258312079529326471186312776261418484439995 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7063792385939974810748566110891840251662415905865294237262555252283696887999 + (19443377556160876852441438727271565025979175380987206162075644236666392237 : Int) * 5) * (35318961929699874053742830554459201258312079529326471186312776261418484439995 : Int) = (7161009273720779195010773304528198076792311782770230268072933473467028849184 : Int) * 5 * 7063792385939974810748566110891840251662415905865294237262555252283696887999 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G008082P06LogY ^ 2) * q11EdgeS005G008082P06LogH3)) = N3.frac (7161009273720779195010773304528198076792311782770230268072933473467028849184) (35318961929699874053742830554459201258312079529326471186312776261418484439995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35318961929699874053742830554459201258312079529326471186312776261418484439995 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (35318961929699874053742830554459201258312079529326471186312776261418484439995 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7161009273720779195010773304528198076792311782770230268072933473467028849184 : Int) * 35318961929699874053742830554459201258312079529326471186312776261418484439995 = (7161009273720779195010773304528198076792311782770230268072933473467028849184 : Int) * 35318961929699874053742830554459201258312079529326471186312776261418484439995 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G008082P06LogY ^ 2) * q11EdgeS005G008082P06LogH3)) = q11EdgeS005G008082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P06LogY ^ 2) 2 3 q11EdgeS005G008082P06LogH3 q11EdgeS005G008082P06LogH2 q11EdgeS005G008082P06LogH3_exact hBridge32
theorem q11EdgeS005G008082P06LogH1_exact : hsum (q11EdgeS005G008082P06LogY ^ 2) 1 5 = q11EdgeS005G008082P06LogH1 := by
  have hBridge1 : q11EdgeS005G008082P06LogY = N3.frac (351395005609) (2550418261161) := by simp only [q11EdgeS005G008082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2550418261161 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2550418261161 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6504633306863498801067921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (351395005609 : Int) * (351395005609 : Int) * (6504633306863498801067921 : Int) = (123478449966949141460881 : Int) * 2550418261161 * 2550418261161 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogY) = N3.frac (123478449966949141460881) (6504633306863498801067921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P06LogY ^ 2) = (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogY) := pow_two q11EdgeS005G008082P06LogY
  have hBridge8 : (q11EdgeS005G008082P06LogY ^ 2) = N3.frac (123478449966949141460881) (6504633306863498801067921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P06LogH1 = N3.frac (77463195702574560921702525368060077148922068350269785859123564503691590570166276533039859683199404569) (229736896131769712635240236331734856214699814132637363591995282764002349854595909423094643827643900395) := by simp only [q11EdgeS005G008082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P06LogH2 = N3.frac (7161009273720779195010773304528198076792311782770230268072933473467028849184) (35318961929699874053742830554459201258312079529326471186312776261418484439995) := by simp only [q11EdgeS005G008082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6504633306863498801067921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (35318961929699874053742830554459201258312079529326471186312776261418484439995 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (229736896131769712635240236331734856214699814132637363591995282764002349854595909423094643827643900395 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (123478449966949141460881 : Int) * (7161009273720779195010773304528198076792311782770230268072933473467028849184 : Int) * (229736896131769712635240236331734856214699814132637363591995282764002349854595909423094643827643900395 : Int) = (884230325317990043289113257481791744022130306057331328458470249024140618634306725341645073984771104 : Int) * 6504633306863498801067921 * 35318961929699874053742830554459201258312079529326471186312776261418484439995 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P06LogY ^ 2) * q11EdgeS005G008082P06LogH2) = N3.frac (884230325317990043289113257481791744022130306057331328458470249024140618634306725341645073984771104) (229736896131769712635240236331734856214699814132637363591995282764002349854595909423094643827643900395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (229736896131769712635240236331734856214699814132637363591995282764002349854595909423094643827643900395 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (229736896131769712635240236331734856214699814132637363591995282764002349854595909423094643827643900395 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 229736896131769712635240236331734856214699814132637363591995282764002349854595909423094643827643900395 + (884230325317990043289113257481791744022130306057331328458470249024140618634306725341645073984771104 : Int) * 3) * (229736896131769712635240236331734856214699814132637363591995282764002349854595909423094643827643900395 : Int) = (77463195702574560921702525368060077148922068350269785859123564503691590570166276533039859683199404569 : Int) * 3 * 229736896131769712635240236331734856214699814132637363591995282764002349854595909423094643827643900395 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G008082P06LogY ^ 2) * q11EdgeS005G008082P06LogH2)) = N3.frac (77463195702574560921702525368060077148922068350269785859123564503691590570166276533039859683199404569) (229736896131769712635240236331734856214699814132637363591995282764002349854595909423094643827643900395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (229736896131769712635240236331734856214699814132637363591995282764002349854595909423094643827643900395 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (229736896131769712635240236331734856214699814132637363591995282764002349854595909423094643827643900395 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (77463195702574560921702525368060077148922068350269785859123564503691590570166276533039859683199404569 : Int) * 229736896131769712635240236331734856214699814132637363591995282764002349854595909423094643827643900395 = (77463195702574560921702525368060077148922068350269785859123564503691590570166276533039859683199404569 : Int) * 229736896131769712635240236331734856214699814132637363591995282764002349854595909423094643827643900395 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G008082P06LogY ^ 2) * q11EdgeS005G008082P06LogH2)) = q11EdgeS005G008082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P06LogY ^ 2) 1 4 q11EdgeS005G008082P06LogH2 q11EdgeS005G008082P06LogH1 q11EdgeS005G008082P06LogH2_exact hBridge32
theorem q11EdgeS005G008082P06LogH0_exact : hsum (q11EdgeS005G008082P06LogY ^ 2) 0 6 = q11EdgeS005G008082P06LogH0 := by
  have hBridge1 : q11EdgeS005G008082P06LogY = N3.frac (351395005609) (2550418261161) := by simp only [q11EdgeS005G008082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2550418261161 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2550418261161 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6504633306863498801067921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (351395005609 : Int) * (351395005609 : Int) * (6504633306863498801067921 : Int) = (123478449966949141460881 : Int) * 2550418261161 * 2550418261161 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogY) = N3.frac (123478449966949141460881) (6504633306863498801067921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P06LogY ^ 2) = (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogY) := pow_two q11EdgeS005G008082P06LogY
  have hBridge8 : (q11EdgeS005G008082P06LogY ^ 2) = N3.frac (123478449966949141460881) (6504633306863498801067921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P06LogH0 = N3.frac (1503919301728989714568969831687646139406066157533815069461093874349150724227561276127237285965539921403839899250821977759894084) (1494354266394149371900081315145524235566565336482350948087938155766809264963372716266060561562320673435682125819463327753728795) := by simp only [q11EdgeS005G008082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P06LogH1 = N3.frac (77463195702574560921702525368060077148922068350269785859123564503691590570166276533039859683199404569) (229736896131769712635240236331734856214699814132637363591995282764002349854595909423094643827643900395) := by simp only [q11EdgeS005G008082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6504633306863498801067921 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (229736896131769712635240236331734856214699814132637363591995282764002349854595909423094643827643900395 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1494354266394149371900081315145524235566565336482350948087938155766809264963372716266060561562320673435682125819463327753728795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (123478449966949141460881 : Int) * (77463195702574560921702525368060077148922068350269785859123564503691590570166276533039859683199404569 : Int) * (1494354266394149371900081315145524235566565336482350948087938155766809264963372716266060561562320673435682125819463327753728795 : Int) = (9565035334840342668888516542121903839500821051464121373155718582341459264188559861176724403219247968157773431358650006165289 : Int) * 6504633306863498801067921 * 229736896131769712635240236331734856214699814132637363591995282764002349854595909423094643827643900395 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P06LogY ^ 2) * q11EdgeS005G008082P06LogH1) = N3.frac (9565035334840342668888516542121903839500821051464121373155718582341459264188559861176724403219247968157773431358650006165289) (1494354266394149371900081315145524235566565336482350948087938155766809264963372716266060561562320673435682125819463327753728795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1494354266394149371900081315145524235566565336482350948087938155766809264963372716266060561562320673435682125819463327753728795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1494354266394149371900081315145524235566565336482350948087938155766809264963372716266060561562320673435682125819463327753728795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1494354266394149371900081315145524235566565336482350948087938155766809264963372716266060561562320673435682125819463327753728795 + (9565035334840342668888516542121903839500821051464121373155718582341459264188559861176724403219247968157773431358650006165289 : Int) * 1) * (1494354266394149371900081315145524235566565336482350948087938155766809264963372716266060561562320673435682125819463327753728795 : Int) = (1503919301728989714568969831687646139406066157533815069461093874349150724227561276127237285965539921403839899250821977759894084 : Int) * 1 * 1494354266394149371900081315145524235566565336482350948087938155766809264963372716266060561562320673435682125819463327753728795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G008082P06LogY ^ 2) * q11EdgeS005G008082P06LogH1)) = N3.frac (1503919301728989714568969831687646139406066157533815069461093874349150724227561276127237285965539921403839899250821977759894084) (1494354266394149371900081315145524235566565336482350948087938155766809264963372716266060561562320673435682125819463327753728795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1494354266394149371900081315145524235566565336482350948087938155766809264963372716266060561562320673435682125819463327753728795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1494354266394149371900081315145524235566565336482350948087938155766809264963372716266060561562320673435682125819463327753728795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1503919301728989714568969831687646139406066157533815069461093874349150724227561276127237285965539921403839899250821977759894084 : Int) * 1494354266394149371900081315145524235566565336482350948087938155766809264963372716266060561562320673435682125819463327753728795 = (1503919301728989714568969831687646139406066157533815069461093874349150724227561276127237285965539921403839899250821977759894084 : Int) * 1494354266394149371900081315145524235566565336482350948087938155766809264963372716266060561562320673435682125819463327753728795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G008082P06LogY ^ 2) * q11EdgeS005G008082P06LogH1)) = q11EdgeS005G008082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P06LogY ^ 2) 0 5 q11EdgeS005G008082P06LogH1 q11EdgeS005G008082P06LogH0 q11EdgeS005G008082P06LogH1_exact hBridge32
theorem q11EdgeS005G008082P06LogP0_exact : (q11EdgeS005G008082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G008082P06LogP0 := by
  have hBridge1 : q11EdgeS005G008082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G008082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G008082P06LogP1_exact : (q11EdgeS005G008082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G008082P06LogP1 := by
  have hBridge1 : q11EdgeS005G008082P06LogP1 = N3.frac (123478449966949141460881) (6504633306863498801067921) := by simp only [q11EdgeS005G008082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P06LogY = N3.frac (351395005609) (2550418261161) := by simp only [q11EdgeS005G008082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2550418261161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2550418261161 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6504633306863498801067921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (351395005609 : Int) * (351395005609 : Int) * (6504633306863498801067921 : Int) = (123478449966949141460881 : Int) * 2550418261161 * 2550418261161 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogY) = N3.frac (123478449966949141460881) (6504633306863498801067921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P06LogY ^ 2) = (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogY) := pow_two q11EdgeS005G008082P06LogY
  have hBridge10 : (q11EdgeS005G008082P06LogY ^ 2) = N3.frac (123478449966949141460881) (6504633306863498801067921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6504633306863498801067921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6504633306863498801067921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (123478449966949141460881 : Int) * (6504633306863498801067921 : Int) = (123478449966949141460881 : Int) * 1 * 6504633306863498801067921 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P06LogP0 * (q11EdgeS005G008082P06LogY ^ 2)) = N3.frac (123478449966949141460881) (6504633306863498801067921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6504633306863498801067921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6504633306863498801067921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (123478449966949141460881 : Int) * 6504633306863498801067921 = (123478449966949141460881 : Int) * 6504633306863498801067921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P06LogP0 * (q11EdgeS005G008082P06LogY ^ 2)) = q11EdgeS005G008082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P06LogY ^ 2) 0 q11EdgeS005G008082P06LogP0 q11EdgeS005G008082P06LogP1 q11EdgeS005G008082P06LogP0_exact hBridge19
theorem q11EdgeS005G008082P06LogP2_exact : (q11EdgeS005G008082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G008082P06LogP2 := by
  have hBridge1 : q11EdgeS005G008082P06LogP2 = N3.frac (15246927606240362433933002279072855318853296161) (42310254456757975758980564788999389005130055262241) := by simp only [q11EdgeS005G008082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P06LogP1 = N3.frac (123478449966949141460881) (6504633306863498801067921) := by simp only [q11EdgeS005G008082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P06LogY = N3.frac (351395005609) (2550418261161) := by simp only [q11EdgeS005G008082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2550418261161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2550418261161 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6504633306863498801067921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (351395005609 : Int) * (351395005609 : Int) * (6504633306863498801067921 : Int) = (123478449966949141460881 : Int) * 2550418261161 * 2550418261161 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogY) = N3.frac (123478449966949141460881) (6504633306863498801067921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P06LogY ^ 2) = (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogY) := pow_two q11EdgeS005G008082P06LogY
  have hBridge10 : (q11EdgeS005G008082P06LogY ^ 2) = N3.frac (123478449966949141460881) (6504633306863498801067921) := hBridge9.trans hBridge8
  have hInt11 : (6504633306863498801067921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6504633306863498801067921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (42310254456757975758980564788999389005130055262241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (123478449966949141460881 : Int) * (123478449966949141460881 : Int) * (42310254456757975758980564788999389005130055262241 : Int) = (15246927606240362433933002279072855318853296161 : Int) * 6504633306863498801067921 * 6504633306863498801067921 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P06LogP1 * (q11EdgeS005G008082P06LogY ^ 2)) = N3.frac (15246927606240362433933002279072855318853296161) (42310254456757975758980564788999389005130055262241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42310254456757975758980564788999389005130055262241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (42310254456757975758980564788999389005130055262241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15246927606240362433933002279072855318853296161 : Int) * 42310254456757975758980564788999389005130055262241 = (15246927606240362433933002279072855318853296161 : Int) * 42310254456757975758980564788999389005130055262241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P06LogP1 * (q11EdgeS005G008082P06LogY ^ 2)) = q11EdgeS005G008082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P06LogY ^ 2) 1 q11EdgeS005G008082P06LogP1 q11EdgeS005G008082P06LogP2 q11EdgeS005G008082P06LogP1_exact hBridge19
theorem q11EdgeS005G008082P06LogP3_exact : (q11EdgeS005G008082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G008082P06LogP3 := by
  have hBridge1 : q11EdgeS005G008082P06LogP3 = N3.frac (1882666987576846233310236028445231616987421218861786749105973688977841) (275212690361297719899294783541240529285548671657089385867372282556507670961) := by simp only [q11EdgeS005G008082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P06LogP2 = N3.frac (15246927606240362433933002279072855318853296161) (42310254456757975758980564788999389005130055262241) := by simp only [q11EdgeS005G008082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P06LogY = N3.frac (351395005609) (2550418261161) := by simp only [q11EdgeS005G008082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2550418261161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2550418261161 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6504633306863498801067921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (351395005609 : Int) * (351395005609 : Int) * (6504633306863498801067921 : Int) = (123478449966949141460881 : Int) * 2550418261161 * 2550418261161 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogY) = N3.frac (123478449966949141460881) (6504633306863498801067921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P06LogY ^ 2) = (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogY) := pow_two q11EdgeS005G008082P06LogY
  have hBridge10 : (q11EdgeS005G008082P06LogY ^ 2) = N3.frac (123478449966949141460881) (6504633306863498801067921) := hBridge9.trans hBridge8
  have hInt11 : (42310254456757975758980564788999389005130055262241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6504633306863498801067921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (275212690361297719899294783541240529285548671657089385867372282556507670961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15246927606240362433933002279072855318853296161 : Int) * (123478449966949141460881 : Int) * (275212690361297719899294783541240529285548671657089385867372282556507670961 : Int) = (1882666987576846233310236028445231616987421218861786749105973688977841 : Int) * 42310254456757975758980564788999389005130055262241 * 6504633306863498801067921 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P06LogP2 * (q11EdgeS005G008082P06LogY ^ 2)) = N3.frac (1882666987576846233310236028445231616987421218861786749105973688977841) (275212690361297719899294783541240529285548671657089385867372282556507670961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (275212690361297719899294783541240529285548671657089385867372282556507670961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (275212690361297719899294783541240529285548671657089385867372282556507670961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1882666987576846233310236028445231616987421218861786749105973688977841 : Int) * 275212690361297719899294783541240529285548671657089385867372282556507670961 = (1882666987576846233310236028445231616987421218861786749105973688977841 : Int) * 275212690361297719899294783541240529285548671657089385867372282556507670961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P06LogP2 * (q11EdgeS005G008082P06LogY ^ 2)) = q11EdgeS005G008082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P06LogY ^ 2) 2 q11EdgeS005G008082P06LogP2 q11EdgeS005G008082P06LogP3 q11EdgeS005G008082P06LogP2_exact hBridge19
theorem q11EdgeS005G008082P06LogP4_exact : (q11EdgeS005G008082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G008082P06LogP4 := by
  have hBridge1 : q11EdgeS005G008082P06LogP4 = N3.frac (232468801429934468494814661306159864577991993232637721400715141293235117289043782734377337921) (1790157632195608150404469374013518360114544006228343092924638566992226102763085008491646575280342081) := by simp only [q11EdgeS005G008082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P06LogP3 = N3.frac (1882666987576846233310236028445231616987421218861786749105973688977841) (275212690361297719899294783541240529285548671657089385867372282556507670961) := by simp only [q11EdgeS005G008082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P06LogY = N3.frac (351395005609) (2550418261161) := by simp only [q11EdgeS005G008082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2550418261161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2550418261161 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6504633306863498801067921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (351395005609 : Int) * (351395005609 : Int) * (6504633306863498801067921 : Int) = (123478449966949141460881 : Int) * 2550418261161 * 2550418261161 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogY) = N3.frac (123478449966949141460881) (6504633306863498801067921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P06LogY ^ 2) = (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogY) := pow_two q11EdgeS005G008082P06LogY
  have hBridge10 : (q11EdgeS005G008082P06LogY ^ 2) = N3.frac (123478449966949141460881) (6504633306863498801067921) := hBridge9.trans hBridge8
  have hInt11 : (275212690361297719899294783541240529285548671657089385867372282556507670961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6504633306863498801067921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1790157632195608150404469374013518360114544006228343092924638566992226102763085008491646575280342081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1882666987576846233310236028445231616987421218861786749105973688977841 : Int) * (123478449966949141460881 : Int) * (1790157632195608150404469374013518360114544006228343092924638566992226102763085008491646575280342081 : Int) = (232468801429934468494814661306159864577991993232637721400715141293235117289043782734377337921 : Int) * 275212690361297719899294783541240529285548671657089385867372282556507670961 * 6504633306863498801067921 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P06LogP3 * (q11EdgeS005G008082P06LogY ^ 2)) = N3.frac (232468801429934468494814661306159864577991993232637721400715141293235117289043782734377337921) (1790157632195608150404469374013518360114544006228343092924638566992226102763085008491646575280342081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1790157632195608150404469374013518360114544006228343092924638566992226102763085008491646575280342081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1790157632195608150404469374013518360114544006228343092924638566992226102763085008491646575280342081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (232468801429934468494814661306159864577991993232637721400715141293235117289043782734377337921 : Int) * 1790157632195608150404469374013518360114544006228343092924638566992226102763085008491646575280342081 = (232468801429934468494814661306159864577991993232637721400715141293235117289043782734377337921 : Int) * 1790157632195608150404469374013518360114544006228343092924638566992226102763085008491646575280342081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P06LogP3 * (q11EdgeS005G008082P06LogY ^ 2)) = q11EdgeS005G008082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P06LogY ^ 2) 3 q11EdgeS005G008082P06LogP3 q11EdgeS005G008082P06LogP4 q11EdgeS005G008082P06LogP3_exact hBridge19
theorem q11EdgeS005G008082P06LogP5_exact : (q11EdgeS005G008082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G008082P06LogP5 := by
  have hBridge1 : q11EdgeS005G008082P06LogP5 = N3.frac (28704887266242798300494238589727161702696385838594551925200798843374654811254531793176521184922550231980237739368401) (11644318958915449651169464793341747290129080544018319076009907707273838428286021165709562817368732520278042538852960995483601) := by simp only [q11EdgeS005G008082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P06LogP4 = N3.frac (232468801429934468494814661306159864577991993232637721400715141293235117289043782734377337921) (1790157632195608150404469374013518360114544006228343092924638566992226102763085008491646575280342081) := by simp only [q11EdgeS005G008082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P06LogY = N3.frac (351395005609) (2550418261161) := by simp only [q11EdgeS005G008082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2550418261161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2550418261161 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6504633306863498801067921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (351395005609 : Int) * (351395005609 : Int) * (6504633306863498801067921 : Int) = (123478449966949141460881 : Int) * 2550418261161 * 2550418261161 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogY) = N3.frac (123478449966949141460881) (6504633306863498801067921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P06LogY ^ 2) = (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogY) := pow_two q11EdgeS005G008082P06LogY
  have hBridge10 : (q11EdgeS005G008082P06LogY ^ 2) = N3.frac (123478449966949141460881) (6504633306863498801067921) := hBridge9.trans hBridge8
  have hInt11 : (1790157632195608150404469374013518360114544006228343092924638566992226102763085008491646575280342081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6504633306863498801067921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11644318958915449651169464793341747290129080544018319076009907707273838428286021165709562817368732520278042538852960995483601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (232468801429934468494814661306159864577991993232637721400715141293235117289043782734377337921 : Int) * (123478449966949141460881 : Int) * (11644318958915449651169464793341747290129080544018319076009907707273838428286021165709562817368732520278042538852960995483601 : Int) = (28704887266242798300494238589727161702696385838594551925200798843374654811254531793176521184922550231980237739368401 : Int) * 1790157632195608150404469374013518360114544006228343092924638566992226102763085008491646575280342081 * 6504633306863498801067921 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P06LogP4 * (q11EdgeS005G008082P06LogY ^ 2)) = N3.frac (28704887266242798300494238589727161702696385838594551925200798843374654811254531793176521184922550231980237739368401) (11644318958915449651169464793341747290129080544018319076009907707273838428286021165709562817368732520278042538852960995483601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11644318958915449651169464793341747290129080544018319076009907707273838428286021165709562817368732520278042538852960995483601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11644318958915449651169464793341747290129080544018319076009907707273838428286021165709562817368732520278042538852960995483601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28704887266242798300494238589727161702696385838594551925200798843374654811254531793176521184922550231980237739368401 : Int) * 11644318958915449651169464793341747290129080544018319076009907707273838428286021165709562817368732520278042538852960995483601 = (28704887266242798300494238589727161702696385838594551925200798843374654811254531793176521184922550231980237739368401 : Int) * 11644318958915449651169464793341747290129080544018319076009907707273838428286021165709562817368732520278042538852960995483601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P06LogP4 * (q11EdgeS005G008082P06LogY ^ 2)) = q11EdgeS005G008082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P06LogY ^ 2) 4 q11EdgeS005G008082P06LogP4 q11EdgeS005G008082P06LogP5 q11EdgeS005G008082P06LogP4_exact hBridge19
theorem q11EdgeS005G008082P06LogP6_exact : (q11EdgeS005G008082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G008082P06LogP6 := by
  have hBridge1 : q11EdgeS005G008082P06LogP6 = N3.frac (3544434986111676889389713776747868263536964449517631294707738287771000681957482712690066552964905376269660313279407879613390179051389021281) (75742024935903534899238935367134333816228255132278182338634294782519759322405233171573817566094297485034117600976068728377879303596193842436642663521) := by simp only [q11EdgeS005G008082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P06LogP5 = N3.frac (28704887266242798300494238589727161702696385838594551925200798843374654811254531793176521184922550231980237739368401) (11644318958915449651169464793341747290129080544018319076009907707273838428286021165709562817368732520278042538852960995483601) := by simp only [q11EdgeS005G008082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P06LogY = N3.frac (351395005609) (2550418261161) := by simp only [q11EdgeS005G008082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2550418261161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2550418261161 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6504633306863498801067921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (351395005609 : Int) * (351395005609 : Int) * (6504633306863498801067921 : Int) = (123478449966949141460881 : Int) * 2550418261161 * 2550418261161 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogY) = N3.frac (123478449966949141460881) (6504633306863498801067921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P06LogY ^ 2) = (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogY) := pow_two q11EdgeS005G008082P06LogY
  have hBridge10 : (q11EdgeS005G008082P06LogY ^ 2) = N3.frac (123478449966949141460881) (6504633306863498801067921) := hBridge9.trans hBridge8
  have hInt11 : (11644318958915449651169464793341747290129080544018319076009907707273838428286021165709562817368732520278042538852960995483601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6504633306863498801067921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (75742024935903534899238935367134333816228255132278182338634294782519759322405233171573817566094297485034117600976068728377879303596193842436642663521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28704887266242798300494238589727161702696385838594551925200798843374654811254531793176521184922550231980237739368401 : Int) * (123478449966949141460881 : Int) * (75742024935903534899238935367134333816228255132278182338634294782519759322405233171573817566094297485034117600976068728377879303596193842436642663521 : Int) = (3544434986111676889389713776747868263536964449517631294707738287771000681957482712690066552964905376269660313279407879613390179051389021281 : Int) * 11644318958915449651169464793341747290129080544018319076009907707273838428286021165709562817368732520278042538852960995483601 * 6504633306863498801067921 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P06LogP5 * (q11EdgeS005G008082P06LogY ^ 2)) = N3.frac (3544434986111676889389713776747868263536964449517631294707738287771000681957482712690066552964905376269660313279407879613390179051389021281) (75742024935903534899238935367134333816228255132278182338634294782519759322405233171573817566094297485034117600976068728377879303596193842436642663521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (75742024935903534899238935367134333816228255132278182338634294782519759322405233171573817566094297485034117600976068728377879303596193842436642663521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (75742024935903534899238935367134333816228255132278182338634294782519759322405233171573817566094297485034117600976068728377879303596193842436642663521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3544434986111676889389713776747868263536964449517631294707738287771000681957482712690066552964905376269660313279407879613390179051389021281 : Int) * 75742024935903534899238935367134333816228255132278182338634294782519759322405233171573817566094297485034117600976068728377879303596193842436642663521 = (3544434986111676889389713776747868263536964449517631294707738287771000681957482712690066552964905376269660313279407879613390179051389021281 : Int) * 75742024935903534899238935367134333816228255132278182338634294782519759322405233171573817566094297485034117600976068728377879303596193842436642663521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P06LogP5 * (q11EdgeS005G008082P06LogY ^ 2)) = q11EdgeS005G008082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P06LogY ^ 2) 5 q11EdgeS005G008082P06LogP5 q11EdgeS005G008082P06LogP6 q11EdgeS005G008082P06LogP5_exact hBridge19
def q11EdgeS005G008082P06LogPositive : QI := ⟨((76229833559 : Rat) / 274877906944), ((304919334267 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G008082P06LogPositive_exact : logPos q11EdgeS005G008082P06LogArgument q11EdgeS005G008082P06LogK = q11EdgeS005G008082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G008082P06LogArgument q11EdgeS005G008082P06LogK q11EdgeS005G008082P06LogDown q11EdgeS005G008082P06LogUp q11EdgeS005G008082P06LogY q11EdgeS005G008082P06LogH0 q11EdgeS005G008082P06LogP6 q11EdgeS005G008082P06LogPositive
    q11EdgeS005G008082P06LogDown_exact q11EdgeS005G008082P06LogUp_exact q11EdgeS005G008082P06LogY_exact q11EdgeS005G008082P06LogH0_exact q11EdgeS005G008082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P06LogDown = N3.frac (1450906633385) (1099511627776) := by simp only [q11EdgeS005G008082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G008082P06LogUp = N3.frac (725453316693) (549755813888) := by simp only [q11EdgeS005G008082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G008082P06LogY = N3.frac (351395005609) (2550418261161) := by simp only [q11EdgeS005G008082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G008082P06LogH0 = N3.frac (1503919301728989714568969831687646139406066157533815069461093874349150724227561276127237285965539921403839899250821977759894084) (1494354266394149371900081315145524235566565336482350948087938155766809264963372716266060561562320673435682125819463327753728795) := by simp only [q11EdgeS005G008082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G008082P06LogP6 = N3.frac (3544434986111676889389713776747868263536964449517631294707738287771000681957482712690066552964905376269660313279407879613390179051389021281) (75742024935903534899238935367134333816228255132278182338634294782519759322405233171573817566094297485034117600976068728377879303596193842436642663521) := by simp only [q11EdgeS005G008082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1450906633385 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G008082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2550418261161 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2550418261161 ≤ (351395005609 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G008082P06LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2550418261161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1494354266394149371900081315145524235566565336482350948087938155766809264963372716266060561562320673435682125819463327753728795 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3811228409655488218545105702407953974545463317140414381387799008948490850145029563373235598059293085479714931104403682579871625377875830995 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (351395005609 : Int) * (1503919301728989714568969831687646139406066157533815069461093874349150724227561276127237285965539921403839899250821977759894084 : Int) * (3811228409655488218545105702407953974545463317140414381387799008948490850145029563373235598059293085479714931104403682579871625377875830995 : Int) = (528469731466541704148866463023232201092601813355220023940449806584195359964330306817121743899534837662415740551380583772798454902425917156 : Int) * 2550418261161 * 1494354266394149371900081315145524235566565336482350948087938155766809264963372716266060561562320673435682125819463327753728795 := by decide +kernel
  have hBridge21 : (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogH0) = N3.frac (528469731466541704148866463023232201092601813355220023940449806584195359964330306817121743899534837662415740551380583772798454902425917156) (3811228409655488218545105702407953974545463317140414381387799008948490850145029563373235598059293085479714931104403682579871625377875830995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (3811228409655488218545105702407953974545463317140414381387799008948490850145029563373235598059293085479714931104403682579871625377875830995 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3811228409655488218545105702407953974545463317140414381387799008948490850145029563373235598059293085479714931104403682579871625377875830995 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (528469731466541704148866463023232201092601813355220023940449806584195359964330306817121743899534837662415740551380583772798454902425917156 : Int) * (3811228409655488218545105702407953974545463317140414381387799008948490850145029563373235598059293085479714931104403682579871625377875830995 : Int) = (1056939462933083408297732926046464402185203626710440047880899613168390719928660613634243487799069675324831481102761167545596909804851834312 : Int) * 1 * 3811228409655488218545105702407953974545463317140414381387799008948490850145029563373235598059293085479714931104403682579871625377875830995 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogH0)) = N3.frac (1056939462933083408297732926046464402185203626710440047880899613168390719928660613634243487799069675324831481102761167545596909804851834312) (3811228409655488218545105702407953974545463317140414381387799008948490850145029563373235598059293085479714931104403682579871625377875830995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2550418261161 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (75742024935903534899238935367134333816228255132278182338634294782519759322405233171573817566094297485034117600976068728377879303596193842436642663521 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (193173843533840195956150244881315612799086987777941995844637378570715539229172974373652052970672855381938569632641370042603139349614534313725157393207936425807881 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (351395005609 : Int) * (3544434986111676889389713776747868263536964449517631294707738287771000681957482712690066552964905376269660313279407879613390179051389021281 : Int) * (193173843533840195956150244881315612799086987777941995844637378570715539229172974373652052970672855381938569632641370042603139349614534313725157393207936425807881 : Int) = (1245496751825448537647494145167221742244364712917081646148219627646994840743992462925246471857686220274431541281342229040946038719268359432278015365129 : Int) * 2550418261161 * 75742024935903534899238935367134333816228255132278182338634294782519759322405233171573817566094297485034117600976068728377879303596193842436642663521 := by decide +kernel
  have hBridge31 : (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogP6) = N3.frac (1245496751825448537647494145167221742244364712917081646148219627646994840743992462925246471857686220274431541281342229040946038719268359432278015365129) (193173843533840195956150244881315612799086987777941995844637378570715539229172974373652052970672855381938569632641370042603139349614534313725157393207936425807881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2550418261161 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2550418261161 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6504633306863498801067921 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (351395005609 : Int) * (351395005609 : Int) * (6504633306863498801067921 : Int) = (123478449966949141460881 : Int) * 2550418261161 * 2550418261161 := by decide +kernel
  have hBridge36 : (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogY) = N3.frac (123478449966949141460881) (6504633306863498801067921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G008082P06LogY ^ 2) = (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogY) := pow_two q11EdgeS005G008082P06LogY
  have hBridge38 : (q11EdgeS005G008082P06LogY ^ 2) = N3.frac (123478449966949141460881) (6504633306863498801067921) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6504633306863498801067921 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6504633306863498801067921 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6504633306863498801067921 - (123478449966949141460881 : Int) * 1) * (6504633306863498801067921 : Int) = (6381154856896549659607040 : Int) * 1 * 6504633306863498801067921 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G008082P06LogY ^ 2)) = N3.frac (6381154856896549659607040) (6504633306863498801067921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (193173843533840195956150244881315612799086987777941995844637378570715539229172974373652052970672855381938569632641370042603139349614534313725157393207936425807881 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6504633306863498801067921 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (189506794885832972463749601596619786697353593916596707490901156513448006259107641297950028453875487737555183665919848438342583352698108192636689524251646429757440 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6381154856896549659607040 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1245496751825448537647494145167221742244364712917081646148219627646994840743992462925246471857686220274431541281342229040946038719268359432278015365129 : Int) * 6504633306863498801067921 * (189506794885832972463749601596619786697353593916596707490901156513448006259107641297950028453875487737555183665919848438342583352698108192636689524251646429757440 : Int) = (1245496751825448537647494145167221742244364712917081646148219627646994840743992462925246471857686220274431541281342229040946038719268359432278015365129 : Int) * 193173843533840195956150244881315612799086987777941995844637378570715539229172974373652052970672855381938569632641370042603139349614534313725157393207936425807881 * (6381154856896549659607040 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogP6) / ((1 : Rat) - (q11EdgeS005G008082P06LogY ^ 2))) = N3.frac (1245496751825448537647494145167221742244364712917081646148219627646994840743992462925246471857686220274431541281342229040946038719268359432278015365129) (189506794885832972463749601596619786697353593916596707490901156513448006259107641297950028453875487737555183665919848438342583352698108192636689524251646429757440) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (189506794885832972463749601596619786697353593916596707490901156513448006259107641297950028453875487737555183665919848438342583352698108192636689524251646429757440 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (94753397442916486231874800798309893348676796958298353745450578256724003129553820648975014226937743868777591832959924219171291676349054096318344762125823214878720 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (1245496751825448537647494145167221742244364712917081646148219627646994840743992462925246471857686220274431541281342229040946038719268359432278015365129 : Int) * (94753397442916486231874800798309893348676796958298353745450578256724003129553820648975014226937743868777591832959924219171291676349054096318344762125823214878720 : Int) = (1245496751825448537647494145167221742244364712917081646148219627646994840743992462925246471857686220274431541281342229040946038719268359432278015365129 : Int) * 1 * 189506794885832972463749601596619786697353593916596707490901156513448006259107641297950028453875487737555183665919848438342583352698108192636689524251646429757440 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogP6) / ((1 : Rat) - (q11EdgeS005G008082P06LogY ^ 2)))) = N3.frac (1245496751825448537647494145167221742244364712917081646148219627646994840743992462925246471857686220274431541281342229040946038719268359432278015365129) (94753397442916486231874800798309893348676796958298353745450578256724003129553820648975014226937743868777591832959924219171291676349054096318344762125823214878720) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G008082P06LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G008082P06LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G008082P06LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G008082P06LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((725453316693 : Int) * 1099511627776 - (1450906633385 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G008082P06LogUp - q11EdgeS005G008082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1450906633385 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1450906633385 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1450906633385 : Int) = (1 : Int) * 1099511627776 * (1450906633385 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G008082P06LogUp - q11EdgeS005G008082P06LogDown) / q11EdgeS005G008082P06LogDown) = N3.frac (1) (1450906633385) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3811228409655488218545105702407953974545463317140414381387799008948490850145029563373235598059293085479714931104403682579871625377875830995 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (94753397442916486231874800798309893348676796958298353745450578256724003129553820648975014226937743868777591832959924219171291676349054096318344762125823214878720 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (60297616554583218511193055053469932130976143518917134201650367981551638355170613140256827235324018825585740257338133594018094703131216243111673939534614773104640 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((1056939462933083408297732926046464402185203626710440047880899613168390719928660613634243487799069675324831481102761167545596909804851834312 : Int) * 94753397442916486231874800798309893348676796958298353745450578256724003129553820648975014226937743868777591832959924219171291676349054096318344762125823214878720 - (1245496751825448537647494145167221742244364712917081646148219627646994840743992462925246471857686220274431541281342229040946038719268359432278015365129 : Int) * 3811228409655488218545105702407953974545463317140414381387799008948490850145029563373235598059293085479714931104403682579871625377875830995) * (60297616554583218511193055053469932130976143518917134201650367981551638355170613140256827235324018825585740257338133594018094703131216243111673939534614773104640 : Int) = (16721886909970409280978878424652274913724168330871349896343814330411135614579389793022346251265957450779363796479466606662649556965409240974678074901489255781091 : Int) * 3811228409655488218545105702407953974545463317140414381387799008948490850145029563373235598059293085479714931104403682579871625377875830995 * 94753397442916486231874800798309893348676796958298353745450578256724003129553820648975014226937743868777591832959924219171291676349054096318344762125823214878720 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogP6) / ((1 : Rat) - (q11EdgeS005G008082P06LogY ^ 2))))) = N3.frac (16721886909970409280978878424652274913724168330871349896343814330411135614579389793022346251265957450779363796479466606662649556965409240974678074901489255781091) (60297616554583218511193055053469932130976143518917134201650367981551638355170613140256827235324018825585740257338133594018094703131216243111673939534614773104640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G008082P06LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (60297616554583218511193055053469932130976143518917134201650367981551638355170613140256827235324018825585740257338133594018094703131216243111673939534614773104640 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (60297616554583218511193055053469932130976143518917134201650367981551638355170613140256827235324018825585740257338133594018094703131216243111673939534614773104640 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((16721886909970409280978878424652274913724168330871349896343814330411135614579389793022346251265957450779363796479466606662649556965409240974678074901489255781091 : Int) * 1 + (0 : Int) * 60297616554583218511193055053469932130976143518917134201650367981551638355170613140256827235324018825585740257338133594018094703131216243111673939534614773104640) * (60297616554583218511193055053469932130976143518917134201650367981551638355170613140256827235324018825585740257338133594018094703131216243111673939534614773104640 : Int) = (16721886909970409280978878424652274913724168330871349896343814330411135614579389793022346251265957450779363796479466606662649556965409240974678074901489255781091 : Int) * 60297616554583218511193055053469932130976143518917134201650367981551638355170613140256827235324018825585740257338133594018094703131216243111673939534614773104640 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogP6) / ((1 : Rat) - (q11EdgeS005G008082P06LogY ^ 2))))) + ((q11EdgeS005G008082P06LogK : Rat) * L2.lo)) = N3.frac (16721886909970409280978878424652274913724168330871349896343814330411135614579389793022346251265957450779363796479466606662649556965409240974678074901489255781091) (60297616554583218511193055053469932130976143518917134201650367981551638355170613140256827235324018825585740257338133594018094703131216243111673939534614773104640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3811228409655488218545105702407953974545463317140414381387799008948490850145029563373235598059293085479714931104403682579871625377875830995 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (94753397442916486231874800798309893348676796958298353745450578256724003129553820648975014226937743868777591832959924219171291676349054096318344762125823214878720 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (663273782100415403623123605588169253440737578708088476218154047797068021906876744542825099588564207081443142830719469534199041734443378674228413334880762504151040 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((1056939462933083408297732926046464402185203626710440047880899613168390719928660613634243487799069675324831481102761167545596909804851834312 : Int) * 94753397442916486231874800798309893348676796958298353745450578256724003129553820648975014226937743868777591832959924219171291676349054096318344762125823214878720 + (1245496751825448537647494145167221742244364712917081646148219627646994840743992462925246471857686220274431541281342229040946038719268359432278015365129 : Int) * 3811228409655488218545105702407953974545463317140414381387799008948490850145029563373235598059293085479714931104403682579871625377875830995) * (663273782100415403623123605588169253440737578708088476218154047797068021906876744542825099588564207081443142830719469534199041734443378674228413334880762504151040 : Int) = (183940756027111456616323942198239942083306956031005954840621100680597566547431215493661703244878982564580608845116174251227936333192746192791215855968274028703807 : Int) * 3811228409655488218545105702407953974545463317140414381387799008948490850145029563373235598059293085479714931104403682579871625377875830995 * 94753397442916486231874800798309893348676796958298353745450578256724003129553820648975014226937743868777591832959924219171291676349054096318344762125823214878720 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogP6) / ((1 : Rat) - (q11EdgeS005G008082P06LogY ^ 2))))) = N3.frac (183940756027111456616323942198239942083306956031005954840621100680597566547431215493661703244878982564580608845116174251227936333192746192791215855968274028703807) (663273782100415403623123605588169253440737578708088476218154047797068021906876744542825099588564207081443142830719469534199041734443378674228413334880762504151040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (663273782100415403623123605588169253440737578708088476218154047797068021906876744542825099588564207081443142830719469534199041734443378674228413334880762504151040 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1450906633385 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (60297616554583218511193055053469932130976143518917134201650367981551638355170613140256827235324018825585740257338133594018094703131216243111673939534614773104640 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((183940756027111456616323942198239942083306956031005954840621100680597566547431215493661703244878982564580608845116174251227936333192746192791215855968274028703807 : Int) * 1450906633385 + (1 : Int) * 663273782100415403623123605588169253440737578708088476218154047797068021906876744542825099588564207081443142830719469534199041734443378674228413334880762504151040) * (60297616554583218511193055053469932130976143518917134201650367981551638355170613140256827235324018825585740257338133594018094703131216243111673939534614773104640 : Int) = (16721886911597145543161942926516469309404756822495042220964349518448058370092770414446418677212801543773649949955814150512229464205309522973935422866879666646301 : Int) * 663273782100415403623123605588169253440737578708088476218154047797068021906876744542825099588564207081443142830719469534199041734443378674228413334880762504151040 * 1450906633385 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogP6) / ((1 : Rat) - (q11EdgeS005G008082P06LogY ^ 2))))) + ((q11EdgeS005G008082P06LogUp - q11EdgeS005G008082P06LogDown) / q11EdgeS005G008082P06LogDown)) = N3.frac (16721886911597145543161942926516469309404756822495042220964349518448058370092770414446418677212801543773649949955814150512229464205309522973935422866879666646301) (60297616554583218511193055053469932130976143518917134201650367981551638355170613140256827235324018825585740257338133594018094703131216243111673939534614773104640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G008082P06LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (60297616554583218511193055053469932130976143518917134201650367981551638355170613140256827235324018825585740257338133594018094703131216243111673939534614773104640 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (60297616554583218511193055053469932130976143518917134201650367981551638355170613140256827235324018825585740257338133594018094703131216243111673939534614773104640 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((16721886911597145543161942926516469309404756822495042220964349518448058370092770414446418677212801543773649949955814150512229464205309522973935422866879666646301 : Int) * 1 + (0 : Int) * 60297616554583218511193055053469932130976143518917134201650367981551638355170613140256827235324018825585740257338133594018094703131216243111673939534614773104640) * (60297616554583218511193055053469932130976143518917134201650367981551638355170613140256827235324018825585740257338133594018094703131216243111673939534614773104640 : Int) = (16721886911597145543161942926516469309404756822495042220964349518448058370092770414446418677212801543773649949955814150512229464205309522973935422866879666646301 : Int) * 60297616554583218511193055053469932130976143518917134201650367981551638355170613140256827235324018825585740257338133594018094703131216243111673939534614773104640 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogP6) / ((1 : Rat) - (q11EdgeS005G008082P06LogY ^ 2))))) + ((q11EdgeS005G008082P06LogUp - q11EdgeS005G008082P06LogDown) / q11EdgeS005G008082P06LogDown)) + ((q11EdgeS005G008082P06LogK : Rat) * L2.hi)) = N3.frac (16721886911597145543161942926516469309404756822495042220964349518448058370092770414446418677212801543773649949955814150512229464205309522973935422866879666646301) (60297616554583218511193055053469932130976143518917134201650367981551638355170613140256827235324018825585740257338133594018094703131216243111673939534614773104640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (60297616554583218511193055053469932130976143518917134201650367981551638355170613140256827235324018825585740257338133594018094703131216243111673939534614773104640 : Nat) := by decide +kernel
  have hInt113 : (304919334236 : Int) * 60297616554583218511193055053469932130976143518917134201650367981551638355170613140256827235324018825585740257338133594018094703131216243111673939534614773104640 ≤ (16721886909970409280978878424652274913724168330871349896343814330411135614579389793022346251265957450779363796479466606662649556965409240974678074901489255781091 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (16721886909970409280978878424652274913724168330871349896343814330411135614579389793022346251265957450779363796479466606662649556965409240974678074901489255781091 : Int) * 1099511627776 < ((304919334236 : Int)+1) * 60297616554583218511193055053469932130976143518917134201650367981551638355170613140256827235324018825585740257338133594018094703131216243111673939534614773104640 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogP6) / ((1 : Rat) - (q11EdgeS005G008082P06LogY ^ 2))))) + ((q11EdgeS005G008082P06LogK : Rat) * L2.lo))) = N3.frac (304919334236) 1099511627776 := root129_rdn_cert (304919334236 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (60297616554583218511193055053469932130976143518917134201650367981551638355170613140256827235324018825585740257338133594018094703131216243111673939534614773104640 : Nat) := by decide +kernel
  have hInt117 : ((304919334267 : Int)-1) * 60297616554583218511193055053469932130976143518917134201650367981551638355170613140256827235324018825585740257338133594018094703131216243111673939534614773104640 < (16721886911597145543161942926516469309404756822495042220964349518448058370092770414446418677212801543773649949955814150512229464205309522973935422866879666646301 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (16721886911597145543161942926516469309404756822495042220964349518448058370092770414446418677212801543773649949955814150512229464205309522973935422866879666646301 : Int) * 1099511627776 ≤ (304919334267 : Int) * 60297616554583218511193055053469932130976143518917134201650367981551638355170613140256827235324018825585740257338133594018094703131216243111673939534614773104640 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogP6) / ((1 : Rat) - (q11EdgeS005G008082P06LogY ^ 2))))) + ((q11EdgeS005G008082P06LogUp - q11EdgeS005G008082P06LogDown) / q11EdgeS005G008082P06LogDown)) + ((q11EdgeS005G008082P06LogK : Rat) * L2.hi))) = N3.frac (304919334267) 1099511627776 := root129_rup_cert (304919334267 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G008082P06LogPositive.lo = N3.frac (76229833559) (274877906944) := by simp only [q11EdgeS005G008082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G008082P06LogPositive.hi = N3.frac (304919334267) (1099511627776) := by simp only [q11EdgeS005G008082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (304919334236 : Int) * 274877906944 = (76229833559 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogP6) / ((1 : Rat) - (q11EdgeS005G008082P06LogY ^ 2))))) + ((q11EdgeS005G008082P06LogK : Rat) * L2.lo))) = q11EdgeS005G008082P06LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (304919334267 : Int) * 1099511627776 = (304919334267 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082P06LogY * q11EdgeS005G008082P06LogP6) / ((1 : Rat) - (q11EdgeS005G008082P06LogY ^ 2))))) + ((q11EdgeS005G008082P06LogUp - q11EdgeS005G008082P06LogDown) / q11EdgeS005G008082P06LogDown)) + ((q11EdgeS005G008082P06LogK : Rat) * L2.hi))) = q11EdgeS005G008082P06LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G008082P06LogValue : QI := ⟨((76229833559 : Rat) / 274877906944), ((304919334267 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G008082P06LogValue_exact : logI q11EdgeS005G008082P06LogArgument = q11EdgeS005G008082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G008082P06LogArgument q11EdgeS005G008082P06LogK q11EdgeS005G008082P06LogPositive q11EdgeS005G008082P06LogValue q11EdgeS005G008082P06LogK_exact q11EdgeS005G008082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P06LogArgument = N3.frac (8667659062626704545605874109373339739584481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (6568439143957869066222210014274762025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 6568439143957869066222210014274762025000000 < (8667659062626704545605874109373339739584481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G008082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082P06LogPositive.lo = N3.frac (76229833559) (274877906944) := by simp only [q11EdgeS005G008082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G008082P06LogPositive.hi = N3.frac (304919334267) (1099511627776) := by simp only [q11EdgeS005G008082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G008082P06LogValue.lo = N3.frac (76229833559) (274877906944) := by simp only [q11EdgeS005G008082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G008082P06LogValue.hi = N3.frac (304919334267) (1099511627776) := by simp only [q11EdgeS005G008082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (76229833559 : Int) * 274877906944 = (76229833559 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G008082P06LogPositive.lo = q11EdgeS005G008082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (304919334267 : Int) * 1099511627776 = (304919334267 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G008082P06LogPositive.hi = q11EdgeS005G008082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G008082P06AtanMagnitude : Rat := ((247906294402963395441 : Rat) / 2933632821575000000000)
def q11EdgeS005G008082P06AtanReduced : Rat := ((247906294402963395441 : Rat) / 2933632821575000000000)
def q11EdgeS005G008082P06AtanRatio : Rat := ((247906294402963395441 : Rat) / 2933632821575000000000)
def q11EdgeS005G008082P06AtanDown : Rat := ((46457049991 : Rat) / 549755813888)
def q11EdgeS005G008082P06AtanUp : Rat := ((92914099983 : Rat) / 1099511627776)
def q11EdgeS005G008082P06AtanIndex : Nat := 0
theorem q11EdgeS005G008082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G008082P06AtanArgument = q11EdgeS005G008082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G008082P06AtanArgument = N3.frac (247906294402963395441) (2933632821575000000000) := by simp only [q11EdgeS005G008082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 2933632821575000000000 ≤ (247906294402963395441 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G008082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G008082P06AtanMagnitude = N3.frac (247906294402963395441) (2933632821575000000000) := by simp only [q11EdgeS005G008082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (247906294402963395441 : Int) * 2933632821575000000000 = (247906294402963395441 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G008082P06AtanArgument = q11EdgeS005G008082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G008082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G008082P06AtanMagnitude = q11EdgeS005G008082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G008082P06AtanMagnitude = N3.frac (247906294402963395441) (2933632821575000000000) := by simp only [q11EdgeS005G008082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (247906294402963395441 : Int) * 1 ≤ (1 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G008082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G008082P06AtanReduced = N3.frac (247906294402963395441) (2933632821575000000000) := by simp only [q11EdgeS005G008082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (247906294402963395441 : Int) * 2933632821575000000000 = (247906294402963395441 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G008082P06AtanMagnitude = q11EdgeS005G008082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G008082P06AtanIndex_exact : atIdx q11EdgeS005G008082P06AtanReduced = q11EdgeS005G008082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G008082P06AtanReduced = N3.frac (247906294402963395441) (2933632821575000000000) := by simp only [q11EdgeS005G008082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (247906294402963395441 : Int) * 8 < (1 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G008082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G008082P06AtanIndex]
theorem q11EdgeS005G008082P06AtanRatio_exact : (q11EdgeS005G008082P06AtanReduced - (q11EdgeS005G008082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G008082P06AtanReduced * ((q11EdgeS005G008082P06AtanIndex : Rat) / 4)) = q11EdgeS005G008082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G008082P06AtanReduced = N3.frac (247906294402963395441) (2933632821575000000000) := by simp only [q11EdgeS005G008082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G008082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G008082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G008082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G008082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((247906294402963395441 : Int) * 1 - (0 : Int) * 2933632821575000000000) * (2933632821575000000000 : Int) = (247906294402963395441 : Int) * 2933632821575000000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G008082P06AtanReduced - ((q11EdgeS005G008082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (247906294402963395441) (2933632821575000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (247906294402963395441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2933632821575000000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082P06AtanReduced * ((q11EdgeS005G008082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G008082P06AtanReduced * ((q11EdgeS005G008082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (247906294402963395441 : Int) * 1 * (2933632821575000000000 : Int) = (247906294402963395441 : Int) * 2933632821575000000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G008082P06AtanReduced - ((q11EdgeS005G008082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G008082P06AtanReduced * ((q11EdgeS005G008082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (247906294402963395441) (2933632821575000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G008082P06AtanRatio = N3.frac (247906294402963395441) (2933632821575000000000) := by simp only [q11EdgeS005G008082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (247906294402963395441 : Int) * 2933632821575000000000 = (247906294402963395441 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G008082P06AtanReduced - ((q11EdgeS005G008082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G008082P06AtanReduced * ((q11EdgeS005G008082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G008082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G008082P06AtanDown_exact : rdn q11EdgeS005G008082P06AtanRatio = q11EdgeS005G008082P06AtanDown := by
  have hBridge1 : q11EdgeS005G008082P06AtanRatio = N3.frac (247906294402963395441) (2933632821575000000000) := by simp only [q11EdgeS005G008082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2933632821575000000000 : Nat) := by decide +kernel
  have hInt3 : (92914099982 : Int) * 2933632821575000000000 ≤ (247906294402963395441 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (247906294402963395441 : Int) * 1099511627776 < ((92914099982 : Int)+1) * 2933632821575000000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G008082P06AtanRatio) = N3.frac (92914099982) 1099511627776 := root129_rdn_cert (92914099982 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G008082P06AtanDown = N3.frac (46457049991) (549755813888) := by simp only [q11EdgeS005G008082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (92914099982 : Int) * 549755813888 = (46457049991 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G008082P06AtanRatio) = q11EdgeS005G008082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G008082P06AtanUp_exact : rup q11EdgeS005G008082P06AtanRatio = q11EdgeS005G008082P06AtanUp := by
  have hBridge1 : q11EdgeS005G008082P06AtanRatio = N3.frac (247906294402963395441) (2933632821575000000000) := by simp only [q11EdgeS005G008082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2933632821575000000000 : Nat) := by decide +kernel
  have hInt3 : ((92914099983 : Int)-1) * 2933632821575000000000 < (247906294402963395441 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (247906294402963395441 : Int) * 1099511627776 ≤ (92914099983 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G008082P06AtanRatio) = N3.frac (92914099983) 1099511627776 := root129_rup_cert (92914099983 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G008082P06AtanUp = N3.frac (92914099983) (1099511627776) := by simp only [q11EdgeS005G008082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (92914099983 : Int) * 1099511627776 = (92914099983 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G008082P06AtanRatio) = q11EdgeS005G008082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G008082P06AtanH0 : Rat := ((792461680909839571693024397729841640266352290713765411725645865730573402605536322914308079931664958776654258101606168447 : Rat) / (315 * 2 ^ 390))
def q11EdgeS005G008082P06AtanH1 : Rat := ((872353745938058301303910201682945802758357700182998236124694819258646300498777185946723437320273 : Rat) / (315 * 2 ^ 312))
def q11EdgeS005G008082P06AtanH2 : Rat := ((1730417605170552490308016100861463304740026575292636088511144010897166047 : Rat) / (315 * 2 ^ 234))
def q11EdgeS005G008082P06AtanH3 : Rat := ((817555295949893715669968686981659473931351656189 : Rat) / (63 * 2 ^ 156))
def q11EdgeS005G008082P06AtanH4 : Rat := ((300465607863221252049205 : Rat) / (9 * 2 ^ 78))
def q11EdgeS005G008082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G008082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G008082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G008082P06AtanP1 : Rat := ((2158257493866273100081 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G008082P06AtanP2 : Rat := ((4658075409829925868218743397789946242206561 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G008082P06AtanP3 : Rat := ((10053326160259648786402077964152697433943251227302187083427831441 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G008082P06AtanP4 : Rat := ((21697666523662231837774183454991542109116708892666825404999206923231700735430191446721 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G008082P06AtanP5 : Rat := ((46829151374105378508955907799136103789010103095597293267948809532175725224110144443445268068167331012284401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G008082P06AtanP6 : Rat := ((101069366884561013473563942843031782601153984541732905852921456854826610187096092309122387855139805684735475373525992947908136481 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G008082P06AtanH6_exact : hsum (-q11EdgeS005G008082P06AtanDown ^ 2) 6 0 = q11EdgeS005G008082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G008082P06AtanDown = N3.frac (46457049991) (549755813888) := by simp only [q11EdgeS005G008082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46457049991 : Int) * (46457049991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2158257493866273100081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanDown) = N3.frac (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P06AtanDown ^ 2) = (q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanDown) := pow_two q11EdgeS005G008082P06AtanDown
  have hBridge8 : (q11EdgeS005G008082P06AtanDown ^ 2) = N3.frac (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P06AtanDown ^ 2)) = N3.frac (-2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G008082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G008082P06AtanH5_exact : hsum (-q11EdgeS005G008082P06AtanDown ^ 2) 5 1 = q11EdgeS005G008082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G008082P06AtanDown = N3.frac (46457049991) (549755813888) := by simp only [q11EdgeS005G008082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46457049991 : Int) * (46457049991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2158257493866273100081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanDown) = N3.frac (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P06AtanDown ^ 2) = (q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanDown) := pow_two q11EdgeS005G008082P06AtanDown
  have hBridge8 : (q11EdgeS005G008082P06AtanDown ^ 2) = N3.frac (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P06AtanDown ^ 2)) = N3.frac (-2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2158257493866273100081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P06AtanDown ^ 2)) * q11EdgeS005G008082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G008082P06AtanDown ^ 2)) * q11EdgeS005G008082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G008082P06AtanDown ^ 2)) * q11EdgeS005G008082P06AtanH6)) = q11EdgeS005G008082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P06AtanDown ^ 2) 5 0 q11EdgeS005G008082P06AtanH6 q11EdgeS005G008082P06AtanH5 q11EdgeS005G008082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_755b4304435eaa66 : q11EdgeS005G008082P06AtanH4 = N3.frac (300465607863221252049205) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G008082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P06AtanH4_exact : hsum (-q11EdgeS005G008082P06AtanDown ^ 2) 4 2 = q11EdgeS005G008082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G008082P06AtanDown = N3.frac (46457049991) (549755813888) := by simp only [q11EdgeS005G008082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46457049991 : Int) * (46457049991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2158257493866273100081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanDown) = N3.frac (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P06AtanDown ^ 2) = (q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanDown) := pow_two q11EdgeS005G008082P06AtanDown
  have hBridge8 : (q11EdgeS005G008082P06AtanDown ^ 2) = N3.frac (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P06AtanDown ^ 2)) = N3.frac (-2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P06AtanH4 = N3.frac (300465607863221252049205) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_755b4304435eaa66
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2158257493866273100081 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-196205226715115736371 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P06AtanDown ^ 2)) * q11EdgeS005G008082P06AtanH5) = N3.frac (-196205226715115736371) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-196205226715115736371 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (300465607863221252049205 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G008082P06AtanDown ^ 2)) * q11EdgeS005G008082P06AtanH5)) = N3.frac (300465607863221252049205) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (300465607863221252049205 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (300465607863221252049205 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G008082P06AtanDown ^ 2)) * q11EdgeS005G008082P06AtanH5)) = q11EdgeS005G008082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P06AtanDown ^ 2) 4 1 q11EdgeS005G008082P06AtanH5 q11EdgeS005G008082P06AtanH4 q11EdgeS005G008082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_67809ef73eb7603b : q11EdgeS005G008082P06AtanH3 = N3.frac (817555295949893715669968686981659473931351656189) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G008082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P06AtanH3_exact : hsum (-q11EdgeS005G008082P06AtanDown ^ 2) 3 3 = q11EdgeS005G008082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G008082P06AtanDown = N3.frac (46457049991) (549755813888) := by simp only [q11EdgeS005G008082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46457049991 : Int) * (46457049991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2158257493866273100081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanDown) = N3.frac (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P06AtanDown ^ 2) = (q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanDown) := pow_two q11EdgeS005G008082P06AtanDown
  have hBridge8 : (q11EdgeS005G008082P06AtanDown ^ 2) = N3.frac (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P06AtanDown ^ 2)) = N3.frac (-2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P06AtanH3 = N3.frac (817555295949893715669968686981659473931351656189) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_67809ef73eb7603b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P06AtanH4 = N3.frac (300465607863221252049205) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_755b4304435eaa66
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-2158257493866273100081 : Int) * (300465607863221252049205 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-648482149819882259943433060178532089301485605 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P06AtanDown ^ 2)) * q11EdgeS005G008082P06AtanH4) = N3.frac (-648482149819882259943433060178532089301485605) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-648482149819882259943433060178532089301485605 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (817555295949893715669968686981659473931351656189 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G008082P06AtanDown ^ 2)) * q11EdgeS005G008082P06AtanH4)) = N3.frac (817555295949893715669968686981659473931351656189) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (817555295949893715669968686981659473931351656189 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (817555295949893715669968686981659473931351656189 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G008082P06AtanDown ^ 2)) * q11EdgeS005G008082P06AtanH4)) = q11EdgeS005G008082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P06AtanDown ^ 2) 3 2 q11EdgeS005G008082P06AtanH4 q11EdgeS005G008082P06AtanH3 q11EdgeS005G008082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e74c9974d0820ca8 : q11EdgeS005G008082P06AtanH2 = N3.frac (1730417605170552490308016100861463304740026575292636088511144010897166047) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G008082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P06AtanH2_exact : hsum (-q11EdgeS005G008082P06AtanDown ^ 2) 2 4 = q11EdgeS005G008082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G008082P06AtanDown = N3.frac (46457049991) (549755813888) := by simp only [q11EdgeS005G008082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46457049991 : Int) * (46457049991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2158257493866273100081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanDown) = N3.frac (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P06AtanDown ^ 2) = (q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanDown) := pow_two q11EdgeS005G008082P06AtanDown
  have hBridge8 : (q11EdgeS005G008082P06AtanDown ^ 2) = N3.frac (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P06AtanDown ^ 2)) = N3.frac (-2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P06AtanH2 = N3.frac (1730417605170552490308016100861463304740026575292636088511144010897166047) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e74c9974d0820ca8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P06AtanH3 = N3.frac (817555295949893715669968686981659473931351656189) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_67809ef73eb7603b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-2158257493866273100081 : Int) * (817555295949893715669968686981659473931351656189 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-1764494844133916825108475286469421855530577138860264677962418700051309 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P06AtanDown ^ 2)) * q11EdgeS005G008082P06AtanH3) = N3.frac (-1764494844133916825108475286469421855530577138860264677962418700051309) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-1764494844133916825108475286469421855530577138860264677962418700051309 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1730417605170552490308016100861463304740026575292636088511144010897166047 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G008082P06AtanDown ^ 2)) * q11EdgeS005G008082P06AtanH3)) = N3.frac (1730417605170552490308016100861463304740026575292636088511144010897166047) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1730417605170552490308016100861463304740026575292636088511144010897166047 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1730417605170552490308016100861463304740026575292636088511144010897166047 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G008082P06AtanDown ^ 2)) * q11EdgeS005G008082P06AtanH3)) = q11EdgeS005G008082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P06AtanDown ^ 2) 2 3 q11EdgeS005G008082P06AtanH3 q11EdgeS005G008082P06AtanH2 q11EdgeS005G008082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6e25bff21666d20b : q11EdgeS005G008082P06AtanH1 = N3.frac (872353745938058301303910201682945802758357700182998236124694819258646300498777185946723437320273) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G008082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P06AtanH1_exact : hsum (-q11EdgeS005G008082P06AtanDown ^ 2) 1 5 = q11EdgeS005G008082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G008082P06AtanDown = N3.frac (46457049991) (549755813888) := by simp only [q11EdgeS005G008082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46457049991 : Int) * (46457049991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2158257493866273100081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanDown) = N3.frac (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P06AtanDown ^ 2) = (q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanDown) := pow_two q11EdgeS005G008082P06AtanDown
  have hBridge8 : (q11EdgeS005G008082P06AtanDown ^ 2) = N3.frac (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P06AtanDown ^ 2)) = N3.frac (-2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P06AtanH1 = N3.frac (872353745938058301303910201682945802758357700182998236124694819258646300498777185946723437320273) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6e25bff21666d20b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P06AtanH2 = N3.frac (1730417605170552490308016100861463304740026575292636088511144010897166047) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e74c9974d0820ca8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-2158257493866273100081 : Int) * (1730417605170552490308016100861463304740026575292636088511144010897166047 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-3734686763877474678422919988159556746657826564847626548896465199686008903438664648632106149807 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P06AtanDown ^ 2)) * q11EdgeS005G008082P06AtanH2) = N3.frac (-3734686763877474678422919988159556746657826564847626548896465199686008903438664648632106149807) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-3734686763877474678422919988159556746657826564847626548896465199686008903438664648632106149807 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (872353745938058301303910201682945802758357700182998236124694819258646300498777185946723437320273 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G008082P06AtanDown ^ 2)) * q11EdgeS005G008082P06AtanH2)) = N3.frac (872353745938058301303910201682945802758357700182998236124694819258646300498777185946723437320273) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (872353745938058301303910201682945802758357700182998236124694819258646300498777185946723437320273 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (872353745938058301303910201682945802758357700182998236124694819258646300498777185946723437320273 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G008082P06AtanDown ^ 2)) * q11EdgeS005G008082P06AtanH2)) = q11EdgeS005G008082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P06AtanDown ^ 2) 1 4 q11EdgeS005G008082P06AtanH2 q11EdgeS005G008082P06AtanH1 q11EdgeS005G008082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fb2980510fb5d760 : q11EdgeS005G008082P06AtanH0 = N3.frac (792461680909839571693024397729841640266352290713765411725645865730573402605536322914308079931664958776654258101606168447) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G008082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P06AtanH0_exact : hsum (-q11EdgeS005G008082P06AtanDown ^ 2) 0 6 = q11EdgeS005G008082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G008082P06AtanDown = N3.frac (46457049991) (549755813888) := by simp only [q11EdgeS005G008082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46457049991 : Int) * (46457049991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2158257493866273100081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanDown) = N3.frac (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P06AtanDown ^ 2) = (q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanDown) := pow_two q11EdgeS005G008082P06AtanDown
  have hBridge8 : (q11EdgeS005G008082P06AtanDown ^ 2) = N3.frac (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P06AtanDown ^ 2)) = N3.frac (-2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P06AtanH0 = N3.frac (792461680909839571693024397729841640266352290713765411725645865730573402605536322914308079931664958776654258101606168447) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fb2980510fb5d760
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P06AtanH1 = N3.frac (872353745938058301303910201682945802758357700182998236124694819258646300498777185946723437320273) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6e25bff21666d20b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-2158257493866273100081 : Int) * (872353745938058301303910201682945802758357700182998236124694819258646300498777185946723437320273 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-1882764009473129226521050689053614044055252978817993100191729299020348307847443011803527766814940542007362182979242113 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P06AtanDown ^ 2)) * q11EdgeS005G008082P06AtanH1) = N3.frac (-1882764009473129226521050689053614044055252978817993100191729299020348307847443011803527766814940542007362182979242113) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-1882764009473129226521050689053614044055252978817993100191729299020348307847443011803527766814940542007362182979242113 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (792461680909839571693024397729841640266352290713765411725645865730573402605536322914308079931664958776654258101606168447 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G008082P06AtanDown ^ 2)) * q11EdgeS005G008082P06AtanH1)) = N3.frac (792461680909839571693024397729841640266352290713765411725645865730573402605536322914308079931664958776654258101606168447) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (792461680909839571693024397729841640266352290713765411725645865730573402605536322914308079931664958776654258101606168447 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (792461680909839571693024397729841640266352290713765411725645865730573402605536322914308079931664958776654258101606168447 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G008082P06AtanDown ^ 2)) * q11EdgeS005G008082P06AtanH1)) = q11EdgeS005G008082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P06AtanDown ^ 2) 0 5 q11EdgeS005G008082P06AtanH1 q11EdgeS005G008082P06AtanH0 q11EdgeS005G008082P06AtanH1_exact hBridge33
theorem q11EdgeS005G008082P06AtanP0_exact : (q11EdgeS005G008082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G008082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G008082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G008082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a8a1e21a5ad13906 : q11EdgeS005G008082P06AtanP1 = N3.frac (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G008082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P06AtanP1_exact : (q11EdgeS005G008082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G008082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G008082P06AtanP1 = N3.frac (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a8a1e21a5ad13906
  have hBridge2 : q11EdgeS005G008082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P06AtanDown = N3.frac (46457049991) (549755813888) := by simp only [q11EdgeS005G008082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46457049991 : Int) * (46457049991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2158257493866273100081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanDown) = N3.frac (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P06AtanDown ^ 2) = (q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanDown) := pow_two q11EdgeS005G008082P06AtanDown
  have hBridge10 : (q11EdgeS005G008082P06AtanDown ^ 2) = N3.frac (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2158257493866273100081 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2158257493866273100081 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P06AtanP0 * (q11EdgeS005G008082P06AtanDown ^ 2)) = N3.frac (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2158257493866273100081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2158257493866273100081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P06AtanP0 * (q11EdgeS005G008082P06AtanDown ^ 2)) = q11EdgeS005G008082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P06AtanDown ^ 2) 0 q11EdgeS005G008082P06AtanP0 q11EdgeS005G008082P06AtanP1 q11EdgeS005G008082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9705987f6c33dcb0 : q11EdgeS005G008082P06AtanP2 = N3.frac (4658075409829925868218743397789946242206561) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G008082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P06AtanP2_exact : (q11EdgeS005G008082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G008082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G008082P06AtanP2 = N3.frac (4658075409829925868218743397789946242206561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9705987f6c33dcb0
  have hBridge2 : q11EdgeS005G008082P06AtanP1 = N3.frac (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a8a1e21a5ad13906
  have hBridge3 : q11EdgeS005G008082P06AtanDown = N3.frac (46457049991) (549755813888) := by simp only [q11EdgeS005G008082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46457049991 : Int) * (46457049991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2158257493866273100081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanDown) = N3.frac (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P06AtanDown ^ 2) = (q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanDown) := pow_two q11EdgeS005G008082P06AtanDown
  have hBridge10 : (q11EdgeS005G008082P06AtanDown ^ 2) = N3.frac (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2158257493866273100081 : Int) * (2158257493866273100081 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4658075409829925868218743397789946242206561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P06AtanP1 * (q11EdgeS005G008082P06AtanDown ^ 2)) = N3.frac (4658075409829925868218743397789946242206561) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4658075409829925868218743397789946242206561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4658075409829925868218743397789946242206561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P06AtanP1 * (q11EdgeS005G008082P06AtanDown ^ 2)) = q11EdgeS005G008082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P06AtanDown ^ 2) 1 q11EdgeS005G008082P06AtanP1 q11EdgeS005G008082P06AtanP2 q11EdgeS005G008082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_811748b729e572d5 : q11EdgeS005G008082P06AtanP3 = N3.frac (10053326160259648786402077964152697433943251227302187083427831441) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G008082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P06AtanP3_exact : (q11EdgeS005G008082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G008082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G008082P06AtanP3 = N3.frac (10053326160259648786402077964152697433943251227302187083427831441) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_811748b729e572d5
  have hBridge2 : q11EdgeS005G008082P06AtanP2 = N3.frac (4658075409829925868218743397789946242206561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9705987f6c33dcb0
  have hBridge3 : q11EdgeS005G008082P06AtanDown = N3.frac (46457049991) (549755813888) := by simp only [q11EdgeS005G008082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46457049991 : Int) * (46457049991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2158257493866273100081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanDown) = N3.frac (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P06AtanDown ^ 2) = (q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanDown) := pow_two q11EdgeS005G008082P06AtanDown
  have hBridge10 : (q11EdgeS005G008082P06AtanDown ^ 2) = N3.frac (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4658075409829925868218743397789946242206561 : Int) * (2158257493866273100081 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (10053326160259648786402077964152697433943251227302187083427831441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P06AtanP2 * (q11EdgeS005G008082P06AtanDown ^ 2)) = N3.frac (10053326160259648786402077964152697433943251227302187083427831441) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10053326160259648786402077964152697433943251227302187083427831441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (10053326160259648786402077964152697433943251227302187083427831441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P06AtanP2 * (q11EdgeS005G008082P06AtanDown ^ 2)) = q11EdgeS005G008082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P06AtanDown ^ 2) 2 q11EdgeS005G008082P06AtanP2 q11EdgeS005G008082P06AtanP3 q11EdgeS005G008082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2594b494124c414d : q11EdgeS005G008082P06AtanP4 = N3.frac (21697666523662231837774183454991542109116708892666825404999206923231700735430191446721) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G008082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P06AtanP4_exact : (q11EdgeS005G008082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G008082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G008082P06AtanP4 = N3.frac (21697666523662231837774183454991542109116708892666825404999206923231700735430191446721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2594b494124c414d
  have hBridge2 : q11EdgeS005G008082P06AtanP3 = N3.frac (10053326160259648786402077964152697433943251227302187083427831441) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_811748b729e572d5
  have hBridge3 : q11EdgeS005G008082P06AtanDown = N3.frac (46457049991) (549755813888) := by simp only [q11EdgeS005G008082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46457049991 : Int) * (46457049991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2158257493866273100081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanDown) = N3.frac (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P06AtanDown ^ 2) = (q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanDown) := pow_two q11EdgeS005G008082P06AtanDown
  have hBridge10 : (q11EdgeS005G008082P06AtanDown ^ 2) = N3.frac (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10053326160259648786402077964152697433943251227302187083427831441 : Int) * (2158257493866273100081 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (21697666523662231837774183454991542109116708892666825404999206923231700735430191446721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P06AtanP3 * (q11EdgeS005G008082P06AtanDown ^ 2)) = N3.frac (21697666523662231837774183454991542109116708892666825404999206923231700735430191446721) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21697666523662231837774183454991542109116708892666825404999206923231700735430191446721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (21697666523662231837774183454991542109116708892666825404999206923231700735430191446721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P06AtanP3 * (q11EdgeS005G008082P06AtanDown ^ 2)) = q11EdgeS005G008082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P06AtanDown ^ 2) 3 q11EdgeS005G008082P06AtanP3 q11EdgeS005G008082P06AtanP4 q11EdgeS005G008082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9ddb8f21cdaef338 : q11EdgeS005G008082P06AtanP5 = N3.frac (46829151374105378508955907799136103789010103095597293267948809532175725224110144443445268068167331012284401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G008082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P06AtanP5_exact : (q11EdgeS005G008082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G008082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G008082P06AtanP5 = N3.frac (46829151374105378508955907799136103789010103095597293267948809532175725224110144443445268068167331012284401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9ddb8f21cdaef338
  have hBridge2 : q11EdgeS005G008082P06AtanP4 = N3.frac (21697666523662231837774183454991542109116708892666825404999206923231700735430191446721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2594b494124c414d
  have hBridge3 : q11EdgeS005G008082P06AtanDown = N3.frac (46457049991) (549755813888) := by simp only [q11EdgeS005G008082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46457049991 : Int) * (46457049991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2158257493866273100081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanDown) = N3.frac (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P06AtanDown ^ 2) = (q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanDown) := pow_two q11EdgeS005G008082P06AtanDown
  have hBridge10 : (q11EdgeS005G008082P06AtanDown ^ 2) = N3.frac (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21697666523662231837774183454991542109116708892666825404999206923231700735430191446721 : Int) * (2158257493866273100081 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (46829151374105378508955907799136103789010103095597293267948809532175725224110144443445268068167331012284401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P06AtanP4 * (q11EdgeS005G008082P06AtanDown ^ 2)) = N3.frac (46829151374105378508955907799136103789010103095597293267948809532175725224110144443445268068167331012284401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46829151374105378508955907799136103789010103095597293267948809532175725224110144443445268068167331012284401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (46829151374105378508955907799136103789010103095597293267948809532175725224110144443445268068167331012284401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P06AtanP4 * (q11EdgeS005G008082P06AtanDown ^ 2)) = q11EdgeS005G008082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P06AtanDown ^ 2) 4 q11EdgeS005G008082P06AtanP4 q11EdgeS005G008082P06AtanP5 q11EdgeS005G008082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_836af08b60098c9a : q11EdgeS005G008082P06AtanP6 = N3.frac (101069366884561013473563942843031782601153984541732905852921456854826610187096092309122387855139805684735475373525992947908136481) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G008082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P06AtanP6_exact : (q11EdgeS005G008082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G008082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G008082P06AtanP6 = N3.frac (101069366884561013473563942843031782601153984541732905852921456854826610187096092309122387855139805684735475373525992947908136481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_836af08b60098c9a
  have hBridge2 : q11EdgeS005G008082P06AtanP5 = N3.frac (46829151374105378508955907799136103789010103095597293267948809532175725224110144443445268068167331012284401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9ddb8f21cdaef338
  have hBridge3 : q11EdgeS005G008082P06AtanDown = N3.frac (46457049991) (549755813888) := by simp only [q11EdgeS005G008082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46457049991 : Int) * (46457049991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2158257493866273100081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanDown) = N3.frac (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P06AtanDown ^ 2) = (q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanDown) := pow_two q11EdgeS005G008082P06AtanDown
  have hBridge10 : (q11EdgeS005G008082P06AtanDown ^ 2) = N3.frac (2158257493866273100081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46829151374105378508955907799136103789010103095597293267948809532175725224110144443445268068167331012284401 : Int) * (2158257493866273100081 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (101069366884561013473563942843031782601153984541732905852921456854826610187096092309122387855139805684735475373525992947908136481 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P06AtanP5 * (q11EdgeS005G008082P06AtanDown ^ 2)) = N3.frac (101069366884561013473563942843031782601153984541732905852921456854826610187096092309122387855139805684735475373525992947908136481) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (101069366884561013473563942843031782601153984541732905852921456854826610187096092309122387855139805684735475373525992947908136481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (101069366884561013473563942843031782601153984541732905852921456854826610187096092309122387855139805684735475373525992947908136481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P06AtanP5 * (q11EdgeS005G008082P06AtanDown ^ 2)) = q11EdgeS005G008082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P06AtanDown ^ 2) 5 q11EdgeS005G008082P06AtanP5 q11EdgeS005G008082P06AtanP6 q11EdgeS005G008082P06AtanP5_exact hBridge19
def q11EdgeS005G008082P06AtanSeries : QI := ⟨((144648160200641090129644995175265100645700240022570370583614050764473121374724512158908546587312563492757403642641438511953695327492448717285517052556934979 : Rat) / (4095 * 2 ^ 507)), ((144648160202204541424298754101495756457045477279663253755469535107196287679830785783866575365807112861356244828917054819091445332123237183641827816816967869 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS005G008082P06AtanShifted : QI := ⟨((144648160200641090129644995175265100645700240022570370583614050764473121374724512158908546587312563492757403642641438511953695327492448717285517052556934979 : Rat) / (4095 * 2 ^ 507)), ((144648160202204541424298754101495756457045477279663253755469535107196287679830785783866575365807112861356244828917054819091445332123237183641827816816967869 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS005G008082P06AtanPositive : QI := ⟨((144648160200641090129644995175265100645700240022570370583614050764473121374724512158908546587312563492757403642641438511953695327492448717285517052556934979 : Rat) / (4095 * 2 ^ 507)), ((144648160202204541424298754101495756457045477279663253755469535107196287679830785783866575365807112861356244828917054819091445332123237183641827816816967869 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS005G008082P06AtanValue : QI := ⟨((2896683561 : Rat) / 34359738368), ((46346936977 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_c27ccb56034532b0 : q11EdgeS005G008082P06AtanSeries.lo = N3.frac (144648160200641090129644995175265100645700240022570370583614050764473121374724512158908546587312563492757403642641438511953695327492448717285517052556934979) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G008082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eb603ac391a379ec : q11EdgeS005G008082P06AtanSeries.hi = N3.frac (144648160202204541424298754101495756457045477279663253755469535107196287679830785783866575365807112861356244828917054819091445332123237183641827816816967869) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G008082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P06AtanSeries_exact : atser q11EdgeS005G008082P06AtanRatio = q11EdgeS005G008082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G008082P06AtanRatio q11EdgeS005G008082P06AtanDown q11EdgeS005G008082P06AtanUp q11EdgeS005G008082P06AtanH0 q11EdgeS005G008082P06AtanP6 q11EdgeS005G008082P06AtanSeries
    q11EdgeS005G008082P06AtanDown_exact q11EdgeS005G008082P06AtanUp_exact q11EdgeS005G008082P06AtanH0_exact q11EdgeS005G008082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P06AtanDown = N3.frac (46457049991) (549755813888) := by simp only [q11EdgeS005G008082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G008082P06AtanUp = N3.frac (92914099983) (1099511627776) := by simp only [q11EdgeS005G008082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G008082P06AtanH0 = N3.frac (792461680909839571693024397729841640266352290713765411725645865730573402605536322914308079931664958776654258101606168447) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fb2980510fb5d760
  have hBridge7 : q11EdgeS005G008082P06AtanP6 = N3.frac (101069366884561013473563942843031782601153984541732905852921456854826610187096092309122387855139805684735475373525992947908136481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_836af08b60098c9a
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (46457049991 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G008082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (46457049991 : Int) * (792461680909839571693024397729841640266352290713765411725645865730573402605536322914308079931664958776654258101606168447 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (36815431925980307345932862951317919994367366924906764804385027561007722301940370606996329278560582853749981072349334524936245833977 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanH0) = N3.frac (36815431925980307345932862951317919994367366924906764804385027561007722301940370606996329278560582853749981072349334524936245833977) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (46457049991 : Int) * (101069366884561013473563942843031782601153984541732905852921456854826610187096092309122387855139805684735475373525992947908136481 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (4695384629914770929030984649593794190303654674144126832978868614501229459098993023525649397923521218989781965039046452318881755373467821671 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanP6) = N3.frac (4695384629914770929030984649593794190303654674144126832978868614501229459098993023525649397923521218989781965039046452318881755373467821671) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (4695384629914770929030984649593794190303654674144126832978868614501229459098993023525649397923521218989781965039046452318881755373467821671 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (4695384629914770929030984649593794190303654674144126832978868614501229459098993023525649397923521218989781965039046452318881755373467821671 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanP6) / (13 : Rat)) = N3.frac (4695384629914770929030984649593794190303654674144126832978868614501229459098993023525649397923521218989781965039046452318881755373467821671) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((36815431925980307345932862951317919994367366924906764804385027561007722301940370606996329278560582853749981072349334524936245833977 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (4695384629914770929030984649593794190303654674144126832978868614501229459098993023525649397923521218989781965039046452318881755373467821671 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (144648160200641090129644995175265100645700240022570370583614050764473121374724512158908546587312563492757403642641438511953695327492448717285517052556934979 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanH0) - ((q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanP6) / (13 : Rat))) = N3.frac (144648160200641090129644995175265100645700240022570370583614050764473121374724512158908546587312563492757403642641438511953695327492448717285517052556934979) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((36815431925980307345932862951317919994367366924906764804385027561007722301940370606996329278560582853749981072349334524936245833977 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (4695384629914770929030984649593794190303654674144126832978868614501229459098993023525649397923521218989781965039046452318881755373467821671 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (144648160200644048221961841480950390166029484112910261886058761564377898061951647933467778952917384651878095461009402074591669926757409612791402337284587709 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanH0) + ((q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanP6) / (13 : Rat))) = N3.frac (144648160200644048221961841480950390166029484112910261886058761564377898061951647933467778952917384651878095461009402074591669926757409612791402337284587709) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((92914099983 : Int) * 549755813888 - (46457049991 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G008082P06AtanUp - q11EdgeS005G008082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((144648160200644048221961841480950390166029484112910261886058761564377898061951647933467778952917384651878095461009402074591669926757409612791402337284587709 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (144648160202204541424298754101495756457045477279663253755469535107196287679830785783866575365807112861356244828917054819091445332123237183641827816816967869 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanH0) + ((q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G008082P06AtanUp - q11EdgeS005G008082P06AtanDown)) = N3.frac (144648160202204541424298754101495756457045477279663253755469535107196287679830785783866575365807112861356244828917054819091445332123237183641827816816967869) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G008082P06AtanSeries.lo = N3.frac (144648160200641090129644995175265100645700240022570370583614050764473121374724512158908546587312563492757403642641438511953695327492448717285517052556934979) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c27ccb56034532b0
  have hBridge52 : q11EdgeS005G008082P06AtanSeries.hi = N3.frac (144648160202204541424298754101495756457045477279663253755469535107196287679830785783866575365807112861356244828917054819091445332123237183641827816816967869) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb603ac391a379ec
  have hInt53 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (144648160200641090129644995175265100645700240022570370583614050764473121374724512158908546587312563492757403642641438511953695327492448717285517052556934979 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (144648160200641090129644995175265100645700240022570370583614050764473121374724512158908546587312563492757403642641438511953695327492448717285517052556934979 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanH0) - ((q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanP6) / (13 : Rat))) = q11EdgeS005G008082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (144648160202204541424298754101495756457045477279663253755469535107196287679830785783866575365807112861356244828917054819091445332123237183641827816816967869 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (144648160202204541424298754101495756457045477279663253755469535107196287679830785783866575365807112861356244828917054819091445332123237183641827816816967869 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanH0) + ((q11EdgeS005G008082P06AtanDown * q11EdgeS005G008082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G008082P06AtanUp - q11EdgeS005G008082P06AtanDown)) = q11EdgeS005G008082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7135ec60df6837d5 : q11EdgeS005G008082P06AtanShifted.lo = N3.frac (144648160200641090129644995175265100645700240022570370583614050764473121374724512158908546587312563492757403642641438511953695327492448717285517052556934979) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G008082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3cd0f37566aaa474 : q11EdgeS005G008082P06AtanShifted.hi = N3.frac (144648160202204541424298754101495756457045477279663253755469535107196287679830785783866575365807112861356244828917054819091445332123237183641827816816967869) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G008082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P06AtanShifted_exact : atanS q11EdgeS005G008082P06AtanReduced = q11EdgeS005G008082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G008082P06AtanReduced q11EdgeS005G008082P06AtanRatio q11EdgeS005G008082P06AtanIndex q11EdgeS005G008082P06AtanSeries q11EdgeS005G008082P06AtanShifted
    q11EdgeS005G008082P06AtanIndex_exact q11EdgeS005G008082P06AtanRatio_exact q11EdgeS005G008082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P06AtanSeries.lo = N3.frac (144648160200641090129644995175265100645700240022570370583614050764473121374724512158908546587312563492757403642641438511953695327492448717285517052556934979) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c27ccb56034532b0
  have hBridge5 : q11EdgeS005G008082P06AtanSeries.hi = N3.frac (144648160202204541424298754101495756457045477279663253755469535107196287679830785783866575365807112861356244828917054819091445332123237183641827816816967869) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb603ac391a379ec
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (144648160200641090129644995175265100645700240022570370583614050764473121374724512158908546587312563492757403642641438511953695327492448717285517052556934979 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (144648160200641090129644995175265100645700240022570370583614050764473121374724512158908546587312563492757403642641438511953695327492448717285517052556934979 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G008082P06AtanSeries.lo) = N3.frac (144648160200641090129644995175265100645700240022570370583614050764473121374724512158908546587312563492757403642641438511953695327492448717285517052556934979) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (144648160202204541424298754101495756457045477279663253755469535107196287679830785783866575365807112861356244828917054819091445332123237183641827816816967869 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (144648160202204541424298754101495756457045477279663253755469535107196287679830785783866575365807112861356244828917054819091445332123237183641827816816967869 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G008082P06AtanSeries.hi) = N3.frac (144648160202204541424298754101495756457045477279663253755469535107196287679830785783866575365807112861356244828917054819091445332123237183641827816816967869) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G008082P06AtanShifted.lo = N3.frac (144648160200641090129644995175265100645700240022570370583614050764473121374724512158908546587312563492757403642641438511953695327492448717285517052556934979) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7135ec60df6837d5
  have hBridge17 : q11EdgeS005G008082P06AtanShifted.hi = N3.frac (144648160202204541424298754101495756457045477279663253755469535107196287679830785783866575365807112861356244828917054819091445332123237183641827816816967869) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3cd0f37566aaa474
  have hInt18 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (144648160200641090129644995175265100645700240022570370583614050764473121374724512158908546587312563492757403642641438511953695327492448717285517052556934979 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (144648160200641090129644995175265100645700240022570370583614050764473121374724512158908546587312563492757403642641438511953695327492448717285517052556934979 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G008082P06AtanSeries.lo) = q11EdgeS005G008082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (144648160202204541424298754101495756457045477279663253755469535107196287679830785783866575365807112861356244828917054819091445332123237183641827816816967869 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (144648160202204541424298754101495756457045477279663253755469535107196287679830785783866575365807112861356244828917054819091445332123237183641827816816967869 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G008082P06AtanSeries.hi) = q11EdgeS005G008082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G008082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_117c2a99fd7ef99c : q11EdgeS005G008082P06AtanPositive.lo = N3.frac (144648160200641090129644995175265100645700240022570370583614050764473121374724512158908546587312563492757403642641438511953695327492448717285517052556934979) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G008082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f7ed51d755cca7c4 : q11EdgeS005G008082P06AtanPositive.hi = N3.frac (144648160202204541424298754101495756457045477279663253755469535107196287679830785783866575365807112861356244828917054819091445332123237183641827816816967869) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G008082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P06AtanPositive_exact : atanP q11EdgeS005G008082P06AtanMagnitude = q11EdgeS005G008082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G008082P06AtanMagnitude q11EdgeS005G008082P06AtanReduced q11EdgeS005G008082P06AtanShifted q11EdgeS005G008082P06AtanPositive
    q11EdgeS005G008082P06AtanReduced_exact q11EdgeS005G008082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P06AtanMagnitude = N3.frac (247906294402963395441) (2933632821575000000000) := by simp only [q11EdgeS005G008082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (247906294402963395441 : Int) * 1 ≤ (1 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G008082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082P06AtanShifted.lo = N3.frac (144648160200641090129644995175265100645700240022570370583614050764473121374724512158908546587312563492757403642641438511953695327492448717285517052556934979) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7135ec60df6837d5
  have hBridge10 : q11EdgeS005G008082P06AtanShifted.hi = N3.frac (144648160202204541424298754101495756457045477279663253755469535107196287679830785783866575365807112861356244828917054819091445332123237183641827816816967869) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3cd0f37566aaa474
  have hBridge11 : q11EdgeS005G008082P06AtanPositive.lo = N3.frac (144648160200641090129644995175265100645700240022570370583614050764473121374724512158908546587312563492757403642641438511953695327492448717285517052556934979) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_117c2a99fd7ef99c
  have hBridge12 : q11EdgeS005G008082P06AtanPositive.hi = N3.frac (144648160202204541424298754101495756457045477279663253755469535107196287679830785783866575365807112861356244828917054819091445332123237183641827816816967869) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f7ed51d755cca7c4
  have hInt13 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt15 : (144648160200641090129644995175265100645700240022570370583614050764473121374724512158908546587312563492757403642641438511953695327492448717285517052556934979 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (144648160200641090129644995175265100645700240022570370583614050764473121374724512158908546587312563492757403642641438511953695327492448717285517052556934979 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G008082P06AtanShifted.lo = q11EdgeS005G008082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt18 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (144648160202204541424298754101495756457045477279663253755469535107196287679830785783866575365807112861356244828917054819091445332123237183641827816816967869 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (144648160202204541424298754101495756457045477279663253755469535107196287679830785783866575365807112861356244828917054819091445332123237183641827816816967869 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G008082P06AtanShifted.hi = q11EdgeS005G008082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G008082P06AtanValue_exact : atanI q11EdgeS005G008082P06AtanArgument = q11EdgeS005G008082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G008082P06AtanArgument q11EdgeS005G008082P06AtanMagnitude q11EdgeS005G008082P06AtanPositive q11EdgeS005G008082P06AtanValue
    q11EdgeS005G008082P06AtanMagnitude_exact q11EdgeS005G008082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P06AtanArgument = N3.frac (247906294402963395441) (2933632821575000000000) := by simp only [q11EdgeS005G008082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 2933632821575000000000 ≤ (247906294402963395441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G008082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082P06AtanPositive.lo = N3.frac (144648160200641090129644995175265100645700240022570370583614050764473121374724512158908546587312563492757403642641438511953695327492448717285517052556934979) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_117c2a99fd7ef99c
  have hBridge10 : q11EdgeS005G008082P06AtanPositive.hi = N3.frac (144648160202204541424298754101495756457045477279663253755469535107196287679830785783866575365807112861356244828917054819091445332123237183641827816816967869) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f7ed51d755cca7c4
  have hInt11 : 0 < ((4095 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (92693873952 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) ≤ (144648160200641090129644995175265100645700240022570370583614050764473121374724512158908546587312563492757403642641438511953695327492448717285517052556934979 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 297395733529338218627618084719708218483756612313391039923682028618015083633081928599034270799869505814217844625838739233721181254571830836959222173358096384 rfl
  have hInt13 : (144648160200641090129644995175265100645700240022570370583614050764473121374724512158908546587312563492757403642641438511953695327492448717285517052556934979 : Int) * 1099511627776 < ((92693873952 : Int)+1) * ((4095 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1418384687505503503958495426769446153142118482540541800131879974883254407090392286088580580793676417197990919726463147586470135936519456785873458847889227775 rfl
  have hBridge14 : (rdn q11EdgeS005G008082P06AtanPositive.lo) = N3.frac (92693873952) 1099511627776 := root129_rdn_cert (92693873952 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4095 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt16 : ((92693873954 : Int)-1) * ((4095 * 2 ^ 507 : Nat) : Int) < (144648160202204541424298754101495756457045477279663253755469535107196287679830785783866575365807112861356244828917054819091445332123237183641827816816967869 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 300648190427745579338462848394749631708998895371279739768550069788899966956866075834214338218028475871222797112174327463279628593234403235785908175308324863 rfl
  have hInt17 : (144648160202204541424298754101495756457045477279663253755469535107196287679830785783866575365807112861356244828917054819091445332123237183641827816816967869 : Int) * 1099511627776 ≤ (92693873954 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1415132230607096143247650663094404739916876199482653100287011933712369523766608138853400513375517447140985967240127559356911688597856884387046772845938999296 rfl
  have hBridge18 : (rup q11EdgeS005G008082P06AtanPositive.hi) = N3.frac (92693873954) 1099511627776 := root129_rup_cert (92693873954 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G008082P06AtanValue.lo = N3.frac (2896683561) (34359738368) := by simp only [q11EdgeS005G008082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G008082P06AtanValue.hi = N3.frac (46346936977) (549755813888) := by simp only [q11EdgeS005G008082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (92693873952 : Int) * 34359738368 = (2896683561 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G008082P06AtanPositive.lo) = q11EdgeS005G008082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (92693873954 : Int) * 549755813888 = (46346936977 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G008082P06AtanPositive.hi) = q11EdgeS005G008082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G008082P06 : EV := ⟨⟨((7247590159 : Rat) / 549755813888), ((7247590161 : Rat) / 549755813888)⟩, ⟨((76229833559 : Rat) / 549755813888), ((304919334267 : Rat) / 2199023255552)⟩, ⟨((2896683561 : Rat) / 34359738368), ((46346936977 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G008082P06AtU_exact : edge q11EdgeS005G008082P06U q11EdgeS005G008082Y = q11EdgeS005G008082P06 := by
  refine q11Edge082_exact q11EdgeS005G008082P06U q11EdgeS005G008082Y q11EdgeS005G008082P06LogArgument q11EdgeS005G008082P06AtanArgument q11EdgeS005G008082P06LogValue q11EdgeS005G008082P06AtanValue q11EdgeS005G008082P06
    q11EdgeS005G008082P06LogArgument_exact q11EdgeS005G008082P06AtanArgument_exact q11EdgeS005G008082P06LogValue_exact q11EdgeS005G008082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P06U = N3.frac (247906294402963395441) (2562896631539764045000) := by simp only [q11EdgeS005G008082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 2562896631539764045000 ≤ (247906294402963395441 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G008082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (512579326307952809 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 512579326307952809 ≤ (586726564315000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G008082P06LogValue.lo = N3.frac (76229833559) (274877906944) := by simp only [q11EdgeS005G008082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G008082P06LogValue.hi = N3.frac (304919334267) (1099511627776) := by simp only [q11EdgeS005G008082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (76229833559 : Int) * (549755813888 : Int) = (76229833559 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P06LogValue.lo) = N3.frac (76229833559) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (304919334267 : Int) * (2199023255552 : Int) = (304919334267 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P06LogValue.hi) = N3.frac (304919334267) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G008082P06AtanValue.lo = N3.frac (2896683561) (34359738368) := by simp only [q11EdgeS005G008082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G008082P06AtanValue.hi = N3.frac (46346936977) (549755813888) := by simp only [q11EdgeS005G008082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((76229833559 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-473525980329 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P06LogValue.lo) - (1 : Rat)) = N3.frac (-473525980329) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1408967323582956633194454056960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (247906294402963395441 : Int) * (-473525980329 : Int) * (1408967323582956633194454056960000 : Int) = (-117390071086892927588902014280089 : Int) * 2562896631539764045000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P06LogValue.lo) - (1 : Rat))) = N3.frac (-117390071086892927588902014280089) (1408967323582956633194454056960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (275188930387296217420791808 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (586726564315000000 : Int) * (2896683561 : Int) * (275188930387296217420791808 : Int) = (26555643650832339464296875 : Int) * 512579326307952809 * 34359738368 := by decide +kernel
  have hBridge52 : (q11EdgeS005G008082Y * q11EdgeS005G008082P06AtanValue.lo) = N3.frac (26555643650832339464296875) (275188930387296217420791808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1408967323582956633194454056960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (275188930387296217420791808 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1408967323582956633194454056960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-117390071086892927588902014280089 : Int) * 275188930387296217420791808 + (26555643650832339464296875 : Int) * 1408967323582956633194454056960000) * (1408967323582956633194454056960000 : Int) = (18574824405368650468297985719911 : Int) * 1408967323582956633194454056960000 * 275188930387296217420791808 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P06AtanValue.lo)) = N3.frac (18574824405368650468297985719911) (1408967323582956633194454056960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((304919334267 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1894103921285 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1894103921285) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1127173858866365306555563245568000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (247906294402963395441 : Int) * (-1894103921285 : Int) * (1127173858866365306555563245568000 : Int) = (-93912056867977323045823238372337 : Int) * 2562896631539764045000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P06LogValue.hi) - (1 : Rat))) = N3.frac (-93912056867977323045823238372337) (1127173858866365306555563245568000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (107390802102359499481284608 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (586726564315000000 : Int) * (46346936977 : Int) * (107390802102359499481284608 : Int) = (10363178010304513024296875 : Int) * 512579326307952809 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G008082Y * q11EdgeS005G008082P06AtanValue.hi) = N3.frac (10363178010304513024296875) (107390802102359499481284608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1127173858866365306555563245568000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (107390802102359499481284608 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1127173858866365306555563245568000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-93912056867977323045823238372337 : Int) * 107390802102359499481284608 + (10363178010304513024296875 : Int) * 1127173858866365306555563245568000) * (1127173858866365306555563245568000 : Int) = (14859859528178845657196761627663 : Int) * 1127173858866365306555563245568000 * 107390802102359499481284608 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P06AtanValue.hi)) = N3.frac (14859859528178845657196761627663) (1127173858866365306555563245568000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1408967323582956633194454056960000 : Nat) := by decide +kernel
  have hInt79 : (14495180318 : Int) * 1408967323582956633194454056960000 ≤ (18574824405368650468297985719911 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (18574824405368650468297985719911 : Int) * 1099511627776 < ((14495180318 : Int)+1) * 1408967323582956633194454056960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P06AtanValue.lo))) = N3.frac (14495180318) 1099511627776 := root129_rdn_cert (14495180318 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1127173858866365306555563245568000 : Nat) := by decide +kernel
  have hInt83 : ((14495180322 : Int)-1) * 1127173858866365306555563245568000 < (14859859528178845657196761627663 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (14859859528178845657196761627663 : Int) * 1099511627776 ≤ (14495180322 : Int) * 1127173858866365306555563245568000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P06AtanValue.hi))) = N3.frac (14495180322) 1099511627776 := root129_rup_cert (14495180322 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G008082P06.g.lo = N3.frac (7247590159) (549755813888) := by simp only [q11EdgeS005G008082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (14495180318 : Int) * 549755813888 = (7247590159 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P06AtanValue.lo))) = q11EdgeS005G008082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G008082P06.g.hi = N3.frac (7247590161) (549755813888) := by simp only [q11EdgeS005G008082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (14495180322 : Int) * 549755813888 = (7247590161 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P06AtanValue.hi))) = q11EdgeS005G008082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G008082P06.l.lo = N3.frac (76229833559) (549755813888) := by simp only [q11EdgeS005G008082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (76229833559 : Int) * 549755813888 = (76229833559 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P06LogValue.lo) = q11EdgeS005G008082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G008082P06.l.hi = N3.frac (304919334267) (2199023255552) := by simp only [q11EdgeS005G008082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (304919334267 : Int) * 2199023255552 = (304919334267 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P06LogValue.hi) = q11EdgeS005G008082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G008082P06.a.lo = N3.frac (2896683561) (34359738368) := by simp only [q11EdgeS005G008082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (2896683561 : Int) * 34359738368 = (2896683561 : Int) * 34359738368 := by decide +kernel
  have hBridge110 : q11EdgeS005G008082P06AtanValue.lo = q11EdgeS005G008082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G008082P06.a.hi = N3.frac (46346936977) (549755813888) := by simp only [q11EdgeS005G008082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (46346936977 : Int) * 549755813888 = (46346936977 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G008082P06AtanValue.hi = q11EdgeS005G008082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G008082P06_exact : edge (q11EdgeS005G008082X - pinnedEdge 6) q11EdgeS005G008082Y = q11EdgeS005G008082P06 := by
  rw [q11EdgeS005G008082P06U_exact]
  exact q11EdgeS005G008082P06AtU_exact

end Li2Lean.P0.Q11Data
end
