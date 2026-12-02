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

def q11EdgeS005G008082P00U : Rat := ((2170078768057786429191 : Rat) / 2562896631539764045000)
def q11EdgeS005G008082P00LogArgument : Rat := ((13315443391397295815615813304774646456914481 : Rat) / 6568439143957869066222210014274762025000000)
def q11EdgeS005G008082P00AtanArgument : Rat := ((2170078768057786429191 : Rat) / 2933632821575000000000)
theorem q11EdgeS005G008082P00U_exact : q11EdgeS005G008082X - pinnedEdge 0 = q11EdgeS005G008082P00U := by
  have hBridge1 : q11EdgeS005G008082X = N3.frac (2810802925942727440441) (2562896631539764045000) := by simp only [q11EdgeS005G008082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((2810802925942727440441 : Int) * 32 - (8 : Int) * 2562896631539764045000) * (2562896631539764045000 : Int) = (2170078768057786429191 : Int) * 2562896631539764045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G008082X - pinnedEdge 0) = N3.frac (2170078768057786429191) (2562896631539764045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G008082P00U = N3.frac (2170078768057786429191) (2562896631539764045000) := by simp only [q11EdgeS005G008082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2170078768057786429191 : Int) * 2562896631539764045000 = (2170078768057786429191 : Int) * 2562896631539764045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G008082X - pinnedEdge 0) = q11EdgeS005G008082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G008082P00LogArgument_exact : q11EdgeS005G008082P00U ^ 2 + q11EdgeS005G008082Y ^ 2 = q11EdgeS005G008082P00LogArgument := by
  have hBridge1 : q11EdgeS005G008082P00U = N3.frac (2170078768057786429191) (2562896631539764045000) := by simp only [q11EdgeS005G008082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2170078768057786429191 : Int) * (2170078768057786429191 : Int) * (6568439143957869066222210014274762025000000 : Int) = (4709241859575200030135188304774646456914481 : Int) * 2562896631539764045000 * 2562896631539764045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P00U * q11EdgeS005G008082P00U) = N3.frac (4709241859575200030135188304774646456914481) (6568439143957869066222210014274762025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P00U ^ 2) = (q11EdgeS005G008082P00U * q11EdgeS005G008082P00U) := pow_two q11EdgeS005G008082P00U
  have hBridge8 : (q11EdgeS005G008082P00U ^ 2) = N3.frac (4709241859575200030135188304774646456914481) (6568439143957869066222210014274762025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4709241859575200030135188304774646456914481 : Int) * 262737565758314762648888400570990481 + (344248061272883831419225000000000000 : Int) * 6568439143957869066222210014274762025000000) * (6568439143957869066222210014274762025000000 : Int) = (13315443391397295815615813304774646456914481 : Int) * 6568439143957869066222210014274762025000000 * 262737565758314762648888400570990481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G008082P00U ^ 2) + (q11EdgeS005G008082Y ^ 2)) = N3.frac (13315443391397295815615813304774646456914481) (6568439143957869066222210014274762025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G008082P00LogArgument = N3.frac (13315443391397295815615813304774646456914481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13315443391397295815615813304774646456914481 : Int) * 6568439143957869066222210014274762025000000 = (13315443391397295815615813304774646456914481 : Int) * 6568439143957869066222210014274762025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G008082P00U ^ 2) + (q11EdgeS005G008082Y ^ 2)) = q11EdgeS005G008082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G008082P00AtanArgument_exact : q11EdgeS005G008082P00U / q11EdgeS005G008082Y = q11EdgeS005G008082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G008082P00U = N3.frac (2170078768057786429191) (2562896631539764045000) := by simp only [q11EdgeS005G008082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082Y = N3.frac (586726564315000000) (512579326307952809) := by simp only [q11EdgeS005G008082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (586726564315000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2170078768057786429191 : Int) * 512579326307952809 * (2933632821575000000000 : Int) = (2170078768057786429191 : Int) * 2562896631539764045000 * (586726564315000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P00U / q11EdgeS005G008082Y) = N3.frac (2170078768057786429191) (2933632821575000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G008082P00AtanArgument = N3.frac (2170078768057786429191) (2933632821575000000000) := by simp only [q11EdgeS005G008082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2170078768057786429191 : Int) * 2933632821575000000000 = (2170078768057786429191 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G008082P00U / q11EdgeS005G008082Y) = q11EdgeS005G008082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G008082P00LogK : Int := 1
def q11EdgeS005G008082P00LogDown : Rat := ((1114456914113 : Rat) / 1099511627776)
def q11EdgeS005G008082P00LogUp : Rat := ((557228457057 : Rat) / 549755813888)
def q11EdgeS005G008082P00LogY : Rat := ((14945286337 : Rat) / 2213968541889)
theorem q11EdgeS005G008082P00LogK_exact : logRed q11EdgeS005G008082P00LogArgument = q11EdgeS005G008082P00LogK := by
  have hBridge1 : q11EdgeS005G008082P00LogArgument = N3.frac (13315443391397295815615813304774646456914481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (6568439143957869066222210014274762025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (2026874815262702743956157640081390802723921 : Int) * 13315443391397295815615813304774646456914481 + (-4108850865872082408292523657324785814822390 : Int) * 6568439143957869066222210014274762025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G008082P00LogArgument.num = (13315443391397295815615813304774646456914481 : Int) ∧ q11EdgeS005G008082P00LogArgument.den = (6568439143957869066222210014274762025000000 : Nat) := N3.canonical hInt2 (2026874815262702743956157640081390802723921) (-4108850865872082408292523657324785814822390) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13315443391397295815615813304774646456914481 := by decide +kernel
  have hInt6 : (13315443391397295815615813304774646456914481 : Nat) < 2 ^ (143 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 13315443391397295815615813304774646456914481 = 143 := N3.log2 hInt5 hInt6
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
  have hInt21 : (13315443391397295815615813304774646456914481 : Int) * 1 * (13136878287915738132444420028549524050000000 : Int) = (13315443391397295815615813304774646456914481 : Int) * 6568439143957869066222210014274762025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082P00LogArgument / pow2z (1 : Int)) = N3.frac (13315443391397295815615813304774646456914481) (13136878287915738132444420028549524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (13315443391397295815615813304774646456914481 : Int) * 3 ≤ (4 : Int) * 13136878287915738132444420028549524050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G008082P00LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (13136878287915738132444420028549524050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 13136878287915738132444420028549524050000000 ≤ (13315443391397295815615813304774646456914481 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G008082P00LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G008082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G008082P00LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13315443391397295815615813304774646456914481 : Int) - (Nat.log2 6568439143957869066222210014274762025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G008082P00LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G008082P00LogDown_exact : rdn (q11EdgeS005G008082P00LogArgument / pow2z q11EdgeS005G008082P00LogK) = q11EdgeS005G008082P00LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G008082P00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G008082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G008082P00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P00LogArgument = N3.frac (13315443391397295815615813304774646456914481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (13136878287915738132444420028549524050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13315443391397295815615813304774646456914481 : Int) * 1 * (13136878287915738132444420028549524050000000 : Int) = (13315443391397295815615813304774646456914481 : Int) * 6568439143957869066222210014274762025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P00LogArgument / pow2z q11EdgeS005G008082P00LogK) = N3.frac (13315443391397295815615813304774646456914481) (13136878287915738132444420028549524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13136878287915738132444420028549524050000000 : Nat) := by decide +kernel
  have hInt17 : (1114456914113 : Int) * 13136878287915738132444420028549524050000000 ≤ (13315443391397295815615813304774646456914481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (13315443391397295815615813304774646456914481 : Int) * 1099511627776 < ((1114456914113 : Int)+1) * 13136878287915738132444420028549524050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G008082P00LogArgument / pow2z q11EdgeS005G008082P00LogK)) = N3.frac (1114456914113) 1099511627776 := root129_rdn_cert (1114456914113 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G008082P00LogDown = N3.frac (1114456914113) (1099511627776) := by simp only [q11EdgeS005G008082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1114456914113 : Int) * 1099511627776 = (1114456914113 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G008082P00LogArgument / pow2z q11EdgeS005G008082P00LogK)) = q11EdgeS005G008082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G008082P00LogUp_exact : rup (q11EdgeS005G008082P00LogArgument / pow2z q11EdgeS005G008082P00LogK) = q11EdgeS005G008082P00LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G008082P00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G008082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G008082P00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P00LogArgument = N3.frac (13315443391397295815615813304774646456914481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (13136878287915738132444420028549524050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13315443391397295815615813304774646456914481 : Int) * 1 * (13136878287915738132444420028549524050000000 : Int) = (13315443391397295815615813304774646456914481 : Int) * 6568439143957869066222210014274762025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P00LogArgument / pow2z q11EdgeS005G008082P00LogK) = N3.frac (13315443391397295815615813304774646456914481) (13136878287915738132444420028549524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13136878287915738132444420028549524050000000 : Nat) := by decide +kernel
  have hInt17 : ((1114456914114 : Int)-1) * 13136878287915738132444420028549524050000000 < (13315443391397295815615813304774646456914481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (13315443391397295815615813304774646456914481 : Int) * 1099511627776 ≤ (1114456914114 : Int) * 13136878287915738132444420028549524050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G008082P00LogArgument / pow2z q11EdgeS005G008082P00LogK)) = N3.frac (1114456914114) 1099511627776 := root129_rup_cert (1114456914114 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G008082P00LogUp = N3.frac (557228457057) (549755813888) := by simp only [q11EdgeS005G008082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1114456914114 : Int) * 549755813888 = (557228457057 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G008082P00LogArgument / pow2z q11EdgeS005G008082P00LogK)) = q11EdgeS005G008082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G008082P00LogY_exact : logCoordinate q11EdgeS005G008082P00LogDown = q11EdgeS005G008082P00LogY := by
  have hBridge1 : q11EdgeS005G008082P00LogDown = N3.frac (1114456914113) (1099511627776) := by simp only [q11EdgeS005G008082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1114456914113 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (14945286337 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G008082P00LogDown - (1 : Rat)) = N3.frac (14945286337) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1114456914113 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2213968541889 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G008082P00LogDown + (1 : Rat)) = N3.frac (2213968541889) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2213968541889 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2213968541889 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14945286337 : Int) * 1099511627776 * (2213968541889 : Int) = (14945286337 : Int) * 1099511627776 * (2213968541889 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G008082P00LogDown - (1 : Rat)) / (q11EdgeS005G008082P00LogDown + (1 : Rat))) = N3.frac (14945286337) (2213968541889) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G008082P00LogDown = ((q11EdgeS005G008082P00LogDown - (1 : Rat)) / (q11EdgeS005G008082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G008082P00LogDown = N3.frac (14945286337) (2213968541889) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G008082P00LogY = N3.frac (14945286337) (2213968541889) := by simp only [q11EdgeS005G008082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2213968541889 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2213968541889 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14945286337 : Int) * 2213968541889 = (14945286337 : Int) * 2213968541889 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G008082P00LogDown = q11EdgeS005G008082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G008082P00LogH0 : Rat := ((363128661587227403092457839134054959189101092947590015749122653144905678239507448414165783821640367314204431995807180880247044 : Rat) / 363123145766525896770874327682522229450751858327551663943797505903776979958075988561439943091310102448256909558405410121018795)
def q11EdgeS005G008082P00LogH1 : Rat := ((24694580913431255244609154125233793791766894832893238648745634588839365421201272973147359902671029721 : Rat) / 74081717194734697383643430812190028294058120661727383301215252260306282720730194286276846907746692395)
def q11EdgeS005G008082P00LogH2 : Rat := ((3022819957907303792859815374949479878089946860504945677963265226474946747424 : Rat) / 15113607839389248291242544136141536854899262352056206754663393143592379853995)
def q11EdgeS005G008082P00LogH3 : Rat := ((88099330087596284103414077416086694819213297716925 : Rat) / 616673453511909153514876505786273412592562901508719)
def q11EdgeS005G008082P00LogH4 : Rat := ((1997045703832163203498876 : Rat) / 17972741249738384074857177)
def q11EdgeS005G008082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G008082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G008082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G008082P00LogP1 : Rat := ((223361583694918877569 : Rat) / 4901656704474104747688321)
def q11EdgeS005G008082P00LogP2 : Rat := ((49890397070702250583702309855758811349761 : Rat) / 24026238448515941046034149576088574516593359799041)
def q11EdgeS005G008082P00LogP3 : Rat := ((11143598100880396345882555440367374018677543105620531996411009 : Rat) / 117768372774461674996695149112791196271942304041996416270104362157862700161)
def q11EdgeS005G008082P00LogP4 : Rat := ((2489051719872335705827588174642273283682397660689549320724947799053836110674757121 : Rat) / 577260133984945693898520240094987233460193148013460129619859108521867138083611903529429975904519681)
def q11EdgeS005G008082P00LogP5 : Rat := ((555958534049246488545944960428247565918694509122242313282791976515677849797485698920865220747009918849 : Rat) / 2829531005972929065747072683240432956759105389565337641120500046003456986686306404374856699412805993103300593961600598345601)
def q11EdgeS005G008082P00LogP6 : Rat := ((124179778633945176095222672982688421026746374920827510197458402293156488851596494043289983288113711746655722486456856398081 : Rat) / 13869389625944565881298672221307991414303218469340944548517440145489167587264233579965590452459619598748240293035907598395097798089036666121789425921)
theorem q11EdgeS005G008082P00LogH6_exact : hsum (q11EdgeS005G008082P00LogY ^ 2) 6 0 = q11EdgeS005G008082P00LogH6 := by
  have hBridge1 : q11EdgeS005G008082P00LogY = N3.frac (14945286337) (2213968541889) := by simp only [q11EdgeS005G008082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2213968541889 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2213968541889 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4901656704474104747688321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (14945286337 : Int) * (14945286337 : Int) * (4901656704474104747688321 : Int) = (223361583694918877569 : Int) * 2213968541889 * 2213968541889 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogY) = N3.frac (223361583694918877569) (4901656704474104747688321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P00LogY ^ 2) = (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogY) := pow_two q11EdgeS005G008082P00LogY
  have hBridge8 : (q11EdgeS005G008082P00LogY ^ 2) = N3.frac (223361583694918877569) (4901656704474104747688321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G008082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G008082P00LogH5_exact : hsum (q11EdgeS005G008082P00LogY ^ 2) 5 1 = q11EdgeS005G008082P00LogH5 := by
  have hBridge1 : q11EdgeS005G008082P00LogY = N3.frac (14945286337) (2213968541889) := by simp only [q11EdgeS005G008082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2213968541889 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2213968541889 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4901656704474104747688321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (14945286337 : Int) * (14945286337 : Int) * (4901656704474104747688321 : Int) = (223361583694918877569 : Int) * 2213968541889 * 2213968541889 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogY) = N3.frac (223361583694918877569) (4901656704474104747688321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P00LogY ^ 2) = (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogY) := pow_two q11EdgeS005G008082P00LogY
  have hBridge8 : (q11EdgeS005G008082P00LogY ^ 2) = N3.frac (223361583694918877569) (4901656704474104747688321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4901656704474104747688321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (223361583694918877569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4901656704474104747688321 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P00LogY ^ 2) * q11EdgeS005G008082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G008082P00LogY ^ 2) * q11EdgeS005G008082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G008082P00LogY ^ 2) * q11EdgeS005G008082P00LogH6)) = q11EdgeS005G008082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P00LogY ^ 2) 5 0 q11EdgeS005G008082P00LogH6 q11EdgeS005G008082P00LogH5 q11EdgeS005G008082P00LogH6_exact hBridge32
theorem q11EdgeS005G008082P00LogH4_exact : hsum (q11EdgeS005G008082P00LogY ^ 2) 4 2 = q11EdgeS005G008082P00LogH4 := by
  have hBridge1 : q11EdgeS005G008082P00LogY = N3.frac (14945286337) (2213968541889) := by simp only [q11EdgeS005G008082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2213968541889 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2213968541889 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4901656704474104747688321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (14945286337 : Int) * (14945286337 : Int) * (4901656704474104747688321 : Int) = (223361583694918877569 : Int) * 2213968541889 * 2213968541889 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogY) = N3.frac (223361583694918877569) (4901656704474104747688321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P00LogY ^ 2) = (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogY) := pow_two q11EdgeS005G008082P00LogY
  have hBridge8 : (q11EdgeS005G008082P00LogY ^ 2) = N3.frac (223361583694918877569) (4901656704474104747688321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P00LogH4 = N3.frac (1997045703832163203498876) (17972741249738384074857177) := by simp only [q11EdgeS005G008082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4901656704474104747688321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (53918223749215152224571531 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (223361583694918877569 : Int) * (1 : Int) * (53918223749215152224571531 : Int) = (223361583694918877569 : Int) * 4901656704474104747688321 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P00LogY ^ 2) * q11EdgeS005G008082P00LogH5) = N3.frac (223361583694918877569) (53918223749215152224571531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (53918223749215152224571531 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (17972741249738384074857177 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 53918223749215152224571531 + (223361583694918877569 : Int) * 9) * (17972741249738384074857177 : Int) = (1997045703832163203498876 : Int) * 9 * 53918223749215152224571531 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G008082P00LogY ^ 2) * q11EdgeS005G008082P00LogH5)) = N3.frac (1997045703832163203498876) (17972741249738384074857177) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17972741249738384074857177 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17972741249738384074857177 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1997045703832163203498876 : Int) * 17972741249738384074857177 = (1997045703832163203498876 : Int) * 17972741249738384074857177 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G008082P00LogY ^ 2) * q11EdgeS005G008082P00LogH5)) = q11EdgeS005G008082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P00LogY ^ 2) 4 1 q11EdgeS005G008082P00LogH5 q11EdgeS005G008082P00LogH4 q11EdgeS005G008082P00LogH5_exact hBridge32
theorem q11EdgeS005G008082P00LogH3_exact : hsum (q11EdgeS005G008082P00LogY ^ 2) 3 3 = q11EdgeS005G008082P00LogH3 := by
  have hBridge1 : q11EdgeS005G008082P00LogY = N3.frac (14945286337) (2213968541889) := by simp only [q11EdgeS005G008082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2213968541889 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2213968541889 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4901656704474104747688321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (14945286337 : Int) * (14945286337 : Int) * (4901656704474104747688321 : Int) = (223361583694918877569 : Int) * 2213968541889 * 2213968541889 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogY) = N3.frac (223361583694918877569) (4901656704474104747688321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P00LogY ^ 2) = (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogY) := pow_two q11EdgeS005G008082P00LogY
  have hBridge8 : (q11EdgeS005G008082P00LogY ^ 2) = N3.frac (223361583694918877569) (4901656704474104747688321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P00LogH3 = N3.frac (88099330087596284103414077416086694819213297716925) (616673453511909153514876505786273412592562901508719) := by simp only [q11EdgeS005G008082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P00LogH4 = N3.frac (1997045703832163203498876) (17972741249738384074857177) := by simp only [q11EdgeS005G008082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4901656704474104747688321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17972741249738384074857177 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (88096207644558450502125215112324773227508985929817 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (223361583694918877569 : Int) * (1997045703832163203498876 : Int) * (88096207644558450502125215112324773227508985929817 : Int) = (446063291119085898408900537417370243473112444 : Int) * 4901656704474104747688321 * 17972741249738384074857177 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P00LogY ^ 2) * q11EdgeS005G008082P00LogH4) = N3.frac (446063291119085898408900537417370243473112444) (88096207644558450502125215112324773227508985929817) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (88096207644558450502125215112324773227508985929817 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (616673453511909153514876505786273412592562901508719 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 88096207644558450502125215112324773227508985929817 + (446063291119085898408900537417370243473112444 : Int) * 7) * (616673453511909153514876505786273412592562901508719 : Int) = (88099330087596284103414077416086694819213297716925 : Int) * 7 * 88096207644558450502125215112324773227508985929817 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G008082P00LogY ^ 2) * q11EdgeS005G008082P00LogH4)) = N3.frac (88099330087596284103414077416086694819213297716925) (616673453511909153514876505786273412592562901508719) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (616673453511909153514876505786273412592562901508719 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (616673453511909153514876505786273412592562901508719 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (88099330087596284103414077416086694819213297716925 : Int) * 616673453511909153514876505786273412592562901508719 = (88099330087596284103414077416086694819213297716925 : Int) * 616673453511909153514876505786273412592562901508719 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G008082P00LogY ^ 2) * q11EdgeS005G008082P00LogH4)) = q11EdgeS005G008082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P00LogY ^ 2) 3 2 q11EdgeS005G008082P00LogH4 q11EdgeS005G008082P00LogH3 q11EdgeS005G008082P00LogH4_exact hBridge32
theorem q11EdgeS005G008082P00LogH2_exact : hsum (q11EdgeS005G008082P00LogY ^ 2) 2 4 = q11EdgeS005G008082P00LogH2 := by
  have hBridge1 : q11EdgeS005G008082P00LogY = N3.frac (14945286337) (2213968541889) := by simp only [q11EdgeS005G008082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2213968541889 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2213968541889 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4901656704474104747688321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (14945286337 : Int) * (14945286337 : Int) * (4901656704474104747688321 : Int) = (223361583694918877569 : Int) * 2213968541889 * 2213968541889 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogY) = N3.frac (223361583694918877569) (4901656704474104747688321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P00LogY ^ 2) = (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogY) := pow_two q11EdgeS005G008082P00LogY
  have hBridge8 : (q11EdgeS005G008082P00LogY ^ 2) = N3.frac (223361583694918877569) (4901656704474104747688321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P00LogH2 = N3.frac (3022819957907303792859815374949479878089946860504945677963265226474946747424) (15113607839389248291242544136141536854899262352056206754663393143592379853995) := by simp only [q11EdgeS005G008082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P00LogH3 = N3.frac (88099330087596284103414077416086694819213297716925) (616673453511909153514876505786273412592562901508719) := by simp only [q11EdgeS005G008082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4901656704474104747688321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (616673453511909153514876505786273412592562901508719 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3022721567877849658248508827228307370979852470411241350932678628718475970799 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (223361583694918877569 : Int) * (88099330087596284103414077416086694819213297716925 : Int) * (3022721567877849658248508827228307370979852470411241350932678628718475970799 : Int) = (19678005890826922261309544234501422018878018740865406117319551294155325 : Int) * 4901656704474104747688321 * 616673453511909153514876505786273412592562901508719 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P00LogY ^ 2) * q11EdgeS005G008082P00LogH3) = N3.frac (19678005890826922261309544234501422018878018740865406117319551294155325) (3022721567877849658248508827228307370979852470411241350932678628718475970799) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3022721567877849658248508827228307370979852470411241350932678628718475970799 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (15113607839389248291242544136141536854899262352056206754663393143592379853995 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3022721567877849658248508827228307370979852470411241350932678628718475970799 + (19678005890826922261309544234501422018878018740865406117319551294155325 : Int) * 5) * (15113607839389248291242544136141536854899262352056206754663393143592379853995 : Int) = (3022819957907303792859815374949479878089946860504945677963265226474946747424 : Int) * 5 * 3022721567877849658248508827228307370979852470411241350932678628718475970799 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G008082P00LogY ^ 2) * q11EdgeS005G008082P00LogH3)) = N3.frac (3022819957907303792859815374949479878089946860504945677963265226474946747424) (15113607839389248291242544136141536854899262352056206754663393143592379853995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15113607839389248291242544136141536854899262352056206754663393143592379853995 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15113607839389248291242544136141536854899262352056206754663393143592379853995 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3022819957907303792859815374949479878089946860504945677963265226474946747424 : Int) * 15113607839389248291242544136141536854899262352056206754663393143592379853995 = (3022819957907303792859815374949479878089946860504945677963265226474946747424 : Int) * 15113607839389248291242544136141536854899262352056206754663393143592379853995 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G008082P00LogY ^ 2) * q11EdgeS005G008082P00LogH3)) = q11EdgeS005G008082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P00LogY ^ 2) 2 3 q11EdgeS005G008082P00LogH3 q11EdgeS005G008082P00LogH2 q11EdgeS005G008082P00LogH3_exact hBridge32
theorem q11EdgeS005G008082P00LogH1_exact : hsum (q11EdgeS005G008082P00LogY ^ 2) 1 5 = q11EdgeS005G008082P00LogH1 := by
  have hBridge1 : q11EdgeS005G008082P00LogY = N3.frac (14945286337) (2213968541889) := by simp only [q11EdgeS005G008082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2213968541889 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2213968541889 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4901656704474104747688321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (14945286337 : Int) * (14945286337 : Int) * (4901656704474104747688321 : Int) = (223361583694918877569 : Int) * 2213968541889 * 2213968541889 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogY) = N3.frac (223361583694918877569) (4901656704474104747688321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P00LogY ^ 2) = (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogY) := pow_two q11EdgeS005G008082P00LogY
  have hBridge8 : (q11EdgeS005G008082P00LogY ^ 2) = N3.frac (223361583694918877569) (4901656704474104747688321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P00LogH1 = N3.frac (24694580913431255244609154125233793791766894832893238648745634588839365421201272973147359902671029721) (74081717194734697383643430812190028294058120661727383301215252260306282720730194286276846907746692395) := by simp only [q11EdgeS005G008082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P00LogH2 = N3.frac (3022819957907303792859815374949479878089946860504945677963265226474946747424) (15113607839389248291242544136141536854899262352056206754663393143592379853995) := by simp only [q11EdgeS005G008082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4901656704474104747688321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15113607839389248291242544136141536854899262352056206754663393143592379853995 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (74081717194734697383643430812190028294058120661727383301215252260306282720730194286276846907746692395 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (223361583694918877569 : Int) * (3022819957907303792859815374949479878089946860504945677963265226474946747424 : Int) * (74081717194734697383643430812190028294058120661727383301215252260306282720730194286276846907746692395 : Int) = (675181853022783394677187837117693747521278984110881673883835403937847624541544388410933422132256 : Int) * 4901656704474104747688321 * 15113607839389248291242544136141536854899262352056206754663393143592379853995 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P00LogY ^ 2) * q11EdgeS005G008082P00LogH2) = N3.frac (675181853022783394677187837117693747521278984110881673883835403937847624541544388410933422132256) (74081717194734697383643430812190028294058120661727383301215252260306282720730194286276846907746692395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (74081717194734697383643430812190028294058120661727383301215252260306282720730194286276846907746692395 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (74081717194734697383643430812190028294058120661727383301215252260306282720730194286276846907746692395 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 74081717194734697383643430812190028294058120661727383301215252260306282720730194286276846907746692395 + (675181853022783394677187837117693747521278984110881673883835403937847624541544388410933422132256 : Int) * 3) * (74081717194734697383643430812190028294058120661727383301215252260306282720730194286276846907746692395 : Int) = (24694580913431255244609154125233793791766894832893238648745634588839365421201272973147359902671029721 : Int) * 3 * 74081717194734697383643430812190028294058120661727383301215252260306282720730194286276846907746692395 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G008082P00LogY ^ 2) * q11EdgeS005G008082P00LogH2)) = N3.frac (24694580913431255244609154125233793791766894832893238648745634588839365421201272973147359902671029721) (74081717194734697383643430812190028294058120661727383301215252260306282720730194286276846907746692395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (74081717194734697383643430812190028294058120661727383301215252260306282720730194286276846907746692395 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (74081717194734697383643430812190028294058120661727383301215252260306282720730194286276846907746692395 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (24694580913431255244609154125233793791766894832893238648745634588839365421201272973147359902671029721 : Int) * 74081717194734697383643430812190028294058120661727383301215252260306282720730194286276846907746692395 = (24694580913431255244609154125233793791766894832893238648745634588839365421201272973147359902671029721 : Int) * 74081717194734697383643430812190028294058120661727383301215252260306282720730194286276846907746692395 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G008082P00LogY ^ 2) * q11EdgeS005G008082P00LogH2)) = q11EdgeS005G008082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P00LogY ^ 2) 1 4 q11EdgeS005G008082P00LogH2 q11EdgeS005G008082P00LogH1 q11EdgeS005G008082P00LogH2_exact hBridge32
theorem q11EdgeS005G008082P00LogH0_exact : hsum (q11EdgeS005G008082P00LogY ^ 2) 0 6 = q11EdgeS005G008082P00LogH0 := by
  have hBridge1 : q11EdgeS005G008082P00LogY = N3.frac (14945286337) (2213968541889) := by simp only [q11EdgeS005G008082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2213968541889 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2213968541889 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4901656704474104747688321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (14945286337 : Int) * (14945286337 : Int) * (4901656704474104747688321 : Int) = (223361583694918877569 : Int) * 2213968541889 * 2213968541889 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogY) = N3.frac (223361583694918877569) (4901656704474104747688321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P00LogY ^ 2) = (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogY) := pow_two q11EdgeS005G008082P00LogY
  have hBridge8 : (q11EdgeS005G008082P00LogY ^ 2) = N3.frac (223361583694918877569) (4901656704474104747688321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P00LogH0 = N3.frac (363128661587227403092457839134054959189101092947590015749122653144905678239507448414165783821640367314204431995807180880247044) (363123145766525896770874327682522229450751858327551663943797505903776979958075988561439943091310102448256909558405410121018795) := by simp only [q11EdgeS005G008082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P00LogH1 = N3.frac (24694580913431255244609154125233793791766894832893238648745634588839365421201272973147359902671029721) (74081717194734697383643430812190028294058120661727383301215252260306282720730194286276846907746692395) := by simp only [q11EdgeS005G008082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4901656704474104747688321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (74081717194734697383643430812190028294058120661727383301215252260306282720730194286276846907746692395 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (363123145766525896770874327682522229450751858327551663943797505903776979958075988561439943091310102448256909558405410121018795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (223361583694918877569 : Int) * (24694580913431255244609154125233793791766894832893238648745634588839365421201272973147359902671029721 : Int) * (363123145766525896770874327682522229450751858327551663943797505903776979958075988561439943091310102448256909558405410121018795 : Int) = (5515820701506321583511451532729738349234620038351805325147241128698281431459852725840730330264865947522437401770759228249 : Int) * 4901656704474104747688321 * 74081717194734697383643430812190028294058120661727383301215252260306282720730194286276846907746692395 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P00LogY ^ 2) * q11EdgeS005G008082P00LogH1) = N3.frac (5515820701506321583511451532729738349234620038351805325147241128698281431459852725840730330264865947522437401770759228249) (363123145766525896770874327682522229450751858327551663943797505903776979958075988561439943091310102448256909558405410121018795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (363123145766525896770874327682522229450751858327551663943797505903776979958075988561439943091310102448256909558405410121018795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (363123145766525896770874327682522229450751858327551663943797505903776979958075988561439943091310102448256909558405410121018795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 363123145766525896770874327682522229450751858327551663943797505903776979958075988561439943091310102448256909558405410121018795 + (5515820701506321583511451532729738349234620038351805325147241128698281431459852725840730330264865947522437401770759228249 : Int) * 1) * (363123145766525896770874327682522229450751858327551663943797505903776979958075988561439943091310102448256909558405410121018795 : Int) = (363128661587227403092457839134054959189101092947590015749122653144905678239507448414165783821640367314204431995807180880247044 : Int) * 1 * 363123145766525896770874327682522229450751858327551663943797505903776979958075988561439943091310102448256909558405410121018795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G008082P00LogY ^ 2) * q11EdgeS005G008082P00LogH1)) = N3.frac (363128661587227403092457839134054959189101092947590015749122653144905678239507448414165783821640367314204431995807180880247044) (363123145766525896770874327682522229450751858327551663943797505903776979958075988561439943091310102448256909558405410121018795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (363123145766525896770874327682522229450751858327551663943797505903776979958075988561439943091310102448256909558405410121018795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (363123145766525896770874327682522229450751858327551663943797505903776979958075988561439943091310102448256909558405410121018795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (363128661587227403092457839134054959189101092947590015749122653144905678239507448414165783821640367314204431995807180880247044 : Int) * 363123145766525896770874327682522229450751858327551663943797505903776979958075988561439943091310102448256909558405410121018795 = (363128661587227403092457839134054959189101092947590015749122653144905678239507448414165783821640367314204431995807180880247044 : Int) * 363123145766525896770874327682522229450751858327551663943797505903776979958075988561439943091310102448256909558405410121018795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G008082P00LogY ^ 2) * q11EdgeS005G008082P00LogH1)) = q11EdgeS005G008082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P00LogY ^ 2) 0 5 q11EdgeS005G008082P00LogH1 q11EdgeS005G008082P00LogH0 q11EdgeS005G008082P00LogH1_exact hBridge32
theorem q11EdgeS005G008082P00LogP0_exact : (q11EdgeS005G008082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G008082P00LogP0 := by
  have hBridge1 : q11EdgeS005G008082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G008082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G008082P00LogP1_exact : (q11EdgeS005G008082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G008082P00LogP1 := by
  have hBridge1 : q11EdgeS005G008082P00LogP1 = N3.frac (223361583694918877569) (4901656704474104747688321) := by simp only [q11EdgeS005G008082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P00LogY = N3.frac (14945286337) (2213968541889) := by simp only [q11EdgeS005G008082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2213968541889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2213968541889 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4901656704474104747688321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (14945286337 : Int) * (14945286337 : Int) * (4901656704474104747688321 : Int) = (223361583694918877569 : Int) * 2213968541889 * 2213968541889 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogY) = N3.frac (223361583694918877569) (4901656704474104747688321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P00LogY ^ 2) = (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogY) := pow_two q11EdgeS005G008082P00LogY
  have hBridge10 : (q11EdgeS005G008082P00LogY ^ 2) = N3.frac (223361583694918877569) (4901656704474104747688321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4901656704474104747688321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4901656704474104747688321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (223361583694918877569 : Int) * (4901656704474104747688321 : Int) = (223361583694918877569 : Int) * 1 * 4901656704474104747688321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P00LogP0 * (q11EdgeS005G008082P00LogY ^ 2)) = N3.frac (223361583694918877569) (4901656704474104747688321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4901656704474104747688321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4901656704474104747688321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (223361583694918877569 : Int) * 4901656704474104747688321 = (223361583694918877569 : Int) * 4901656704474104747688321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P00LogP0 * (q11EdgeS005G008082P00LogY ^ 2)) = q11EdgeS005G008082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P00LogY ^ 2) 0 q11EdgeS005G008082P00LogP0 q11EdgeS005G008082P00LogP1 q11EdgeS005G008082P00LogP0_exact hBridge19
theorem q11EdgeS005G008082P00LogP2_exact : (q11EdgeS005G008082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G008082P00LogP2 := by
  have hBridge1 : q11EdgeS005G008082P00LogP2 = N3.frac (49890397070702250583702309855758811349761) (24026238448515941046034149576088574516593359799041) := by simp only [q11EdgeS005G008082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P00LogP1 = N3.frac (223361583694918877569) (4901656704474104747688321) := by simp only [q11EdgeS005G008082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P00LogY = N3.frac (14945286337) (2213968541889) := by simp only [q11EdgeS005G008082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2213968541889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2213968541889 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4901656704474104747688321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (14945286337 : Int) * (14945286337 : Int) * (4901656704474104747688321 : Int) = (223361583694918877569 : Int) * 2213968541889 * 2213968541889 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogY) = N3.frac (223361583694918877569) (4901656704474104747688321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P00LogY ^ 2) = (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogY) := pow_two q11EdgeS005G008082P00LogY
  have hBridge10 : (q11EdgeS005G008082P00LogY ^ 2) = N3.frac (223361583694918877569) (4901656704474104747688321) := hBridge9.trans hBridge8
  have hInt11 : (4901656704474104747688321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4901656704474104747688321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (24026238448515941046034149576088574516593359799041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (223361583694918877569 : Int) * (223361583694918877569 : Int) * (24026238448515941046034149576088574516593359799041 : Int) = (49890397070702250583702309855758811349761 : Int) * 4901656704474104747688321 * 4901656704474104747688321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P00LogP1 * (q11EdgeS005G008082P00LogY ^ 2)) = N3.frac (49890397070702250583702309855758811349761) (24026238448515941046034149576088574516593359799041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24026238448515941046034149576088574516593359799041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (24026238448515941046034149576088574516593359799041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (49890397070702250583702309855758811349761 : Int) * 24026238448515941046034149576088574516593359799041 = (49890397070702250583702309855758811349761 : Int) * 24026238448515941046034149576088574516593359799041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P00LogP1 * (q11EdgeS005G008082P00LogY ^ 2)) = q11EdgeS005G008082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P00LogY ^ 2) 1 q11EdgeS005G008082P00LogP1 q11EdgeS005G008082P00LogP2 q11EdgeS005G008082P00LogP1_exact hBridge19
theorem q11EdgeS005G008082P00LogP3_exact : (q11EdgeS005G008082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G008082P00LogP3 := by
  have hBridge1 : q11EdgeS005G008082P00LogP3 = N3.frac (11143598100880396345882555440367374018677543105620531996411009) (117768372774461674996695149112791196271942304041996416270104362157862700161) := by simp only [q11EdgeS005G008082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P00LogP2 = N3.frac (49890397070702250583702309855758811349761) (24026238448515941046034149576088574516593359799041) := by simp only [q11EdgeS005G008082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P00LogY = N3.frac (14945286337) (2213968541889) := by simp only [q11EdgeS005G008082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2213968541889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2213968541889 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4901656704474104747688321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (14945286337 : Int) * (14945286337 : Int) * (4901656704474104747688321 : Int) = (223361583694918877569 : Int) * 2213968541889 * 2213968541889 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogY) = N3.frac (223361583694918877569) (4901656704474104747688321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P00LogY ^ 2) = (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogY) := pow_two q11EdgeS005G008082P00LogY
  have hBridge10 : (q11EdgeS005G008082P00LogY ^ 2) = N3.frac (223361583694918877569) (4901656704474104747688321) := hBridge9.trans hBridge8
  have hInt11 : (24026238448515941046034149576088574516593359799041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4901656704474104747688321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (117768372774461674996695149112791196271942304041996416270104362157862700161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (49890397070702250583702309855758811349761 : Int) * (223361583694918877569 : Int) * (117768372774461674996695149112791196271942304041996416270104362157862700161 : Int) = (11143598100880396345882555440367374018677543105620531996411009 : Int) * 24026238448515941046034149576088574516593359799041 * 4901656704474104747688321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P00LogP2 * (q11EdgeS005G008082P00LogY ^ 2)) = N3.frac (11143598100880396345882555440367374018677543105620531996411009) (117768372774461674996695149112791196271942304041996416270104362157862700161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (117768372774461674996695149112791196271942304041996416270104362157862700161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (117768372774461674996695149112791196271942304041996416270104362157862700161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11143598100880396345882555440367374018677543105620531996411009 : Int) * 117768372774461674996695149112791196271942304041996416270104362157862700161 = (11143598100880396345882555440367374018677543105620531996411009 : Int) * 117768372774461674996695149112791196271942304041996416270104362157862700161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P00LogP2 * (q11EdgeS005G008082P00LogY ^ 2)) = q11EdgeS005G008082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P00LogY ^ 2) 2 q11EdgeS005G008082P00LogP2 q11EdgeS005G008082P00LogP3 q11EdgeS005G008082P00LogP2_exact hBridge19
theorem q11EdgeS005G008082P00LogP4_exact : (q11EdgeS005G008082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G008082P00LogP4 := by
  have hBridge1 : q11EdgeS005G008082P00LogP4 = N3.frac (2489051719872335705827588174642273283682397660689549320724947799053836110674757121) (577260133984945693898520240094987233460193148013460129619859108521867138083611903529429975904519681) := by simp only [q11EdgeS005G008082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P00LogP3 = N3.frac (11143598100880396345882555440367374018677543105620531996411009) (117768372774461674996695149112791196271942304041996416270104362157862700161) := by simp only [q11EdgeS005G008082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P00LogY = N3.frac (14945286337) (2213968541889) := by simp only [q11EdgeS005G008082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2213968541889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2213968541889 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4901656704474104747688321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (14945286337 : Int) * (14945286337 : Int) * (4901656704474104747688321 : Int) = (223361583694918877569 : Int) * 2213968541889 * 2213968541889 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogY) = N3.frac (223361583694918877569) (4901656704474104747688321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P00LogY ^ 2) = (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogY) := pow_two q11EdgeS005G008082P00LogY
  have hBridge10 : (q11EdgeS005G008082P00LogY ^ 2) = N3.frac (223361583694918877569) (4901656704474104747688321) := hBridge9.trans hBridge8
  have hInt11 : (117768372774461674996695149112791196271942304041996416270104362157862700161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4901656704474104747688321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (577260133984945693898520240094987233460193148013460129619859108521867138083611903529429975904519681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11143598100880396345882555440367374018677543105620531996411009 : Int) * (223361583694918877569 : Int) * (577260133984945693898520240094987233460193148013460129619859108521867138083611903529429975904519681 : Int) = (2489051719872335705827588174642273283682397660689549320724947799053836110674757121 : Int) * 117768372774461674996695149112791196271942304041996416270104362157862700161 * 4901656704474104747688321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P00LogP3 * (q11EdgeS005G008082P00LogY ^ 2)) = N3.frac (2489051719872335705827588174642273283682397660689549320724947799053836110674757121) (577260133984945693898520240094987233460193148013460129619859108521867138083611903529429975904519681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (577260133984945693898520240094987233460193148013460129619859108521867138083611903529429975904519681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (577260133984945693898520240094987233460193148013460129619859108521867138083611903529429975904519681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2489051719872335705827588174642273283682397660689549320724947799053836110674757121 : Int) * 577260133984945693898520240094987233460193148013460129619859108521867138083611903529429975904519681 = (2489051719872335705827588174642273283682397660689549320724947799053836110674757121 : Int) * 577260133984945693898520240094987233460193148013460129619859108521867138083611903529429975904519681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P00LogP3 * (q11EdgeS005G008082P00LogY ^ 2)) = q11EdgeS005G008082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P00LogY ^ 2) 3 q11EdgeS005G008082P00LogP3 q11EdgeS005G008082P00LogP4 q11EdgeS005G008082P00LogP3_exact hBridge19
theorem q11EdgeS005G008082P00LogP5_exact : (q11EdgeS005G008082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G008082P00LogP5 := by
  have hBridge1 : q11EdgeS005G008082P00LogP5 = N3.frac (555958534049246488545944960428247565918694509122242313282791976515677849797485698920865220747009918849) (2829531005972929065747072683240432956759105389565337641120500046003456986686306404374856699412805993103300593961600598345601) := by simp only [q11EdgeS005G008082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P00LogP4 = N3.frac (2489051719872335705827588174642273283682397660689549320724947799053836110674757121) (577260133984945693898520240094987233460193148013460129619859108521867138083611903529429975904519681) := by simp only [q11EdgeS005G008082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P00LogY = N3.frac (14945286337) (2213968541889) := by simp only [q11EdgeS005G008082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2213968541889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2213968541889 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4901656704474104747688321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (14945286337 : Int) * (14945286337 : Int) * (4901656704474104747688321 : Int) = (223361583694918877569 : Int) * 2213968541889 * 2213968541889 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogY) = N3.frac (223361583694918877569) (4901656704474104747688321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P00LogY ^ 2) = (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogY) := pow_two q11EdgeS005G008082P00LogY
  have hBridge10 : (q11EdgeS005G008082P00LogY ^ 2) = N3.frac (223361583694918877569) (4901656704474104747688321) := hBridge9.trans hBridge8
  have hInt11 : (577260133984945693898520240094987233460193148013460129619859108521867138083611903529429975904519681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4901656704474104747688321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2829531005972929065747072683240432956759105389565337641120500046003456986686306404374856699412805993103300593961600598345601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2489051719872335705827588174642273283682397660689549320724947799053836110674757121 : Int) * (223361583694918877569 : Int) * (2829531005972929065747072683240432956759105389565337641120500046003456986686306404374856699412805993103300593961600598345601 : Int) = (555958534049246488545944960428247565918694509122242313282791976515677849797485698920865220747009918849 : Int) * 577260133984945693898520240094987233460193148013460129619859108521867138083611903529429975904519681 * 4901656704474104747688321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P00LogP4 * (q11EdgeS005G008082P00LogY ^ 2)) = N3.frac (555958534049246488545944960428247565918694509122242313282791976515677849797485698920865220747009918849) (2829531005972929065747072683240432956759105389565337641120500046003456986686306404374856699412805993103300593961600598345601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2829531005972929065747072683240432956759105389565337641120500046003456986686306404374856699412805993103300593961600598345601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2829531005972929065747072683240432956759105389565337641120500046003456986686306404374856699412805993103300593961600598345601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (555958534049246488545944960428247565918694509122242313282791976515677849797485698920865220747009918849 : Int) * 2829531005972929065747072683240432956759105389565337641120500046003456986686306404374856699412805993103300593961600598345601 = (555958534049246488545944960428247565918694509122242313282791976515677849797485698920865220747009918849 : Int) * 2829531005972929065747072683240432956759105389565337641120500046003456986686306404374856699412805993103300593961600598345601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P00LogP4 * (q11EdgeS005G008082P00LogY ^ 2)) = q11EdgeS005G008082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P00LogY ^ 2) 4 q11EdgeS005G008082P00LogP4 q11EdgeS005G008082P00LogP5 q11EdgeS005G008082P00LogP4_exact hBridge19
theorem q11EdgeS005G008082P00LogP6_exact : (q11EdgeS005G008082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G008082P00LogP6 := by
  have hBridge1 : q11EdgeS005G008082P00LogP6 = N3.frac (124179778633945176095222672982688421026746374920827510197458402293156488851596494043289983288113711746655722486456856398081) (13869389625944565881298672221307991414303218469340944548517440145489167587264233579965590452459619598748240293035907598395097798089036666121789425921) := by simp only [q11EdgeS005G008082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P00LogP5 = N3.frac (555958534049246488545944960428247565918694509122242313282791976515677849797485698920865220747009918849) (2829531005972929065747072683240432956759105389565337641120500046003456986686306404374856699412805993103300593961600598345601) := by simp only [q11EdgeS005G008082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P00LogY = N3.frac (14945286337) (2213968541889) := by simp only [q11EdgeS005G008082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2213968541889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2213968541889 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4901656704474104747688321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (14945286337 : Int) * (14945286337 : Int) * (4901656704474104747688321 : Int) = (223361583694918877569 : Int) * 2213968541889 * 2213968541889 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogY) = N3.frac (223361583694918877569) (4901656704474104747688321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P00LogY ^ 2) = (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogY) := pow_two q11EdgeS005G008082P00LogY
  have hBridge10 : (q11EdgeS005G008082P00LogY ^ 2) = N3.frac (223361583694918877569) (4901656704474104747688321) := hBridge9.trans hBridge8
  have hInt11 : (2829531005972929065747072683240432956759105389565337641120500046003456986686306404374856699412805993103300593961600598345601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4901656704474104747688321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13869389625944565881298672221307991414303218469340944548517440145489167587264233579965590452459619598748240293035907598395097798089036666121789425921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (555958534049246488545944960428247565918694509122242313282791976515677849797485698920865220747009918849 : Int) * (223361583694918877569 : Int) * (13869389625944565881298672221307991414303218469340944548517440145489167587264233579965590452459619598748240293035907598395097798089036666121789425921 : Int) = (124179778633945176095222672982688421026746374920827510197458402293156488851596494043289983288113711746655722486456856398081 : Int) * 2829531005972929065747072683240432956759105389565337641120500046003456986686306404374856699412805993103300593961600598345601 * 4901656704474104747688321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P00LogP5 * (q11EdgeS005G008082P00LogY ^ 2)) = N3.frac (124179778633945176095222672982688421026746374920827510197458402293156488851596494043289983288113711746655722486456856398081) (13869389625944565881298672221307991414303218469340944548517440145489167587264233579965590452459619598748240293035907598395097798089036666121789425921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13869389625944565881298672221307991414303218469340944548517440145489167587264233579965590452459619598748240293035907598395097798089036666121789425921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13869389625944565881298672221307991414303218469340944548517440145489167587264233579965590452459619598748240293035907598395097798089036666121789425921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (124179778633945176095222672982688421026746374920827510197458402293156488851596494043289983288113711746655722486456856398081 : Int) * 13869389625944565881298672221307991414303218469340944548517440145489167587264233579965590452459619598748240293035907598395097798089036666121789425921 = (124179778633945176095222672982688421026746374920827510197458402293156488851596494043289983288113711746655722486456856398081 : Int) * 13869389625944565881298672221307991414303218469340944548517440145489167587264233579965590452459619598748240293035907598395097798089036666121789425921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P00LogP5 * (q11EdgeS005G008082P00LogY ^ 2)) = q11EdgeS005G008082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P00LogY ^ 2) 5 q11EdgeS005G008082P00LogP5 q11EdgeS005G008082P00LogP6 q11EdgeS005G008082P00LogP5_exact hBridge19
def q11EdgeS005G008082P00LogPositive : QI := ⟨((24280250287 : Rat) / 34359738368), ((388484004593 : Rat) / 549755813888)⟩
theorem q11EdgeS005G008082P00LogPositive_exact : logPos q11EdgeS005G008082P00LogArgument q11EdgeS005G008082P00LogK = q11EdgeS005G008082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G008082P00LogArgument q11EdgeS005G008082P00LogK q11EdgeS005G008082P00LogDown q11EdgeS005G008082P00LogUp q11EdgeS005G008082P00LogY q11EdgeS005G008082P00LogH0 q11EdgeS005G008082P00LogP6 q11EdgeS005G008082P00LogPositive
    q11EdgeS005G008082P00LogDown_exact q11EdgeS005G008082P00LogUp_exact q11EdgeS005G008082P00LogY_exact q11EdgeS005G008082P00LogH0_exact q11EdgeS005G008082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P00LogDown = N3.frac (1114456914113) (1099511627776) := by simp only [q11EdgeS005G008082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G008082P00LogUp = N3.frac (557228457057) (549755813888) := by simp only [q11EdgeS005G008082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G008082P00LogY = N3.frac (14945286337) (2213968541889) := by simp only [q11EdgeS005G008082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G008082P00LogH0 = N3.frac (363128661587227403092457839134054959189101092947590015749122653144905678239507448414165783821640367314204431995807180880247044) (363123145766525896770874327682522229450751858327551663943797505903776979958075988561439943091310102448256909558405410121018795) := by simp only [q11EdgeS005G008082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G008082P00LogP6 = N3.frac (124179778633945176095222672982688421026746374920827510197458402293156488851596494043289983288113711746655722486456856398081) (13869389625944565881298672221307991414303218469340944548517440145489167587264233579965590452459619598748240293035907598395097798089036666121789425921) := by simp only [q11EdgeS005G008082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1114456914113 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G008082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2213968541889 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2213968541889 ≤ (14945286337 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G008082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2213968541889 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (363123145766525896770874327682522229450751858327551663943797505903776979958075988561439943091310102448256909558405410121018795 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (803943221558862142898970768782936928846910585116206659576965099391259989455625472745233433496110966704102559124692172729561024597313803755 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14945286337 : Int) * (363128661587227403092457839134054959189101092947590015749122653144905678239507448414165783821640367314204431995807180880247044 : Int) * (803943221558862142898970768782936928846910585116206659576965099391259989455625472745233433496110966704102559124692172729561024597313803755 : Int) = (5427061824592686441149701690958735492975965163741384119452977607783748914146628882393964206202457426548640883531782701696043779877837828 : Int) * 2213968541889 * 363123145766525896770874327682522229450751858327551663943797505903776979958075988561439943091310102448256909558405410121018795 := by decide +kernel
  have hBridge21 : (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogH0) = N3.frac (5427061824592686441149701690958735492975965163741384119452977607783748914146628882393964206202457426548640883531782701696043779877837828) (803943221558862142898970768782936928846910585116206659576965099391259989455625472745233433496110966704102559124692172729561024597313803755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (803943221558862142898970768782936928846910585116206659576965099391259989455625472745233433496110966704102559124692172729561024597313803755 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (803943221558862142898970768782936928846910585116206659576965099391259989455625472745233433496110966704102559124692172729561024597313803755 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (5427061824592686441149701690958735492975965163741384119452977607783748914146628882393964206202457426548640883531782701696043779877837828 : Int) * (803943221558862142898970768782936928846910585116206659576965099391259989455625472745233433496110966704102559124692172729561024597313803755 : Int) = (10854123649185372882299403381917470985951930327482768238905955215567497828293257764787928412404914853097281767063565403392087559755675656 : Int) * 1 * 803943221558862142898970768782936928846910585116206659576965099391259989455625472745233433496110966704102559124692172729561024597313803755 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogH0)) = N3.frac (10854123649185372882299403381917470985951930327482768238905955215567497828293257764787928412404914853097281767063565403392087559755675656) (803943221558862142898970768782936928846910585116206659576965099391259989455625472745233433496110966704102559124692172729561024597313803755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2213968541889 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (13869389625944565881298672221307991414303218469340944548517440145489167587264233579965590452459619598748240293035907598395097798089036666121789425921 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (30706392327042913648561919591521002467908227493486585452887160375595484383819755385597528776824963776692248811177306426738530468560739038290315859797814750904769 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14945286337 : Int) * (124179778633945176095222672982688421026746374920827510197458402293156488851596494043289983288113711746655722486456856398081 : Int) * (30706392327042913648561919591521002467908227493486585452887160375595484383819755385597528776824963776692248811177306426738530468560739038290315859797814750904769 : Int) = (1855902348949585364702990425500792296299136108668522844887803231917761141436657903062283673764804190669650174719707323466211002319297 : Int) * 2213968541889 * 13869389625944565881298672221307991414303218469340944548517440145489167587264233579965590452459619598748240293035907598395097798089036666121789425921 := by decide +kernel
  have hBridge31 : (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogP6) = N3.frac (1855902348949585364702990425500792296299136108668522844887803231917761141436657903062283673764804190669650174719707323466211002319297) (30706392327042913648561919591521002467908227493486585452887160375595484383819755385597528776824963776692248811177306426738530468560739038290315859797814750904769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2213968541889 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2213968541889 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (4901656704474104747688321 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (14945286337 : Int) * (14945286337 : Int) * (4901656704474104747688321 : Int) = (223361583694918877569 : Int) * 2213968541889 * 2213968541889 := by decide +kernel
  have hBridge36 : (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogY) = N3.frac (223361583694918877569) (4901656704474104747688321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G008082P00LogY ^ 2) = (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogY) := pow_two q11EdgeS005G008082P00LogY
  have hBridge38 : (q11EdgeS005G008082P00LogY ^ 2) = N3.frac (223361583694918877569) (4901656704474104747688321) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (4901656704474104747688321 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4901656704474104747688321 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 4901656704474104747688321 - (223361583694918877569 : Int) * 1) * (4901656704474104747688321 : Int) = (4901433342890409828810752 : Int) * 1 * 4901656704474104747688321 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G008082P00LogY ^ 2)) = N3.frac (4901433342890409828810752) (4901656704474104747688321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (30706392327042913648561919591521002467908227493486585452887160375595484383819755385597528776824963776692248811177306426738530468560739038290315859797814750904769 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4901656704474104747688321 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (30704993080046797940792530682304423953937647878932731214344195343874133332088489156525669082869666276521599215743209319051598190183063523742624511333792196067328 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (4901433342890409828810752 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1855902348949585364702990425500792296299136108668522844887803231917761141436657903062283673764804190669650174719707323466211002319297 : Int) * 4901656704474104747688321 * (30704993080046797940792530682304423953937647878932731214344195343874133332088489156525669082869666276521599215743209319051598190183063523742624511333792196067328 : Int) = (1855902348949585364702990425500792296299136108668522844887803231917761141436657903062283673764804190669650174719707323466211002319297 : Int) * 30706392327042913648561919591521002467908227493486585452887160375595484383819755385597528776824963776692248811177306426738530468560739038290315859797814750904769 * (4901433342890409828810752 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogP6) / ((1 : Rat) - (q11EdgeS005G008082P00LogY ^ 2))) = N3.frac (1855902348949585364702990425500792296299136108668522844887803231917761141436657903062283673764804190669650174719707323466211002319297) (30704993080046797940792530682304423953937647878932731214344195343874133332088489156525669082869666276521599215743209319051598190183063523742624511333792196067328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (30704993080046797940792530682304423953937647878932731214344195343874133332088489156525669082869666276521599215743209319051598190183063523742624511333792196067328 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (15352496540023398970396265341152211976968823939466365607172097671937066666044244578262834541434833138260799607871604659525799095091531761871312255666896098033664 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (1855902348949585364702990425500792296299136108668522844887803231917761141436657903062283673764804190669650174719707323466211002319297 : Int) * (15352496540023398970396265341152211976968823939466365607172097671937066666044244578262834541434833138260799607871604659525799095091531761871312255666896098033664 : Int) = (1855902348949585364702990425500792296299136108668522844887803231917761141436657903062283673764804190669650174719707323466211002319297 : Int) * 1 * 30704993080046797940792530682304423953937647878932731214344195343874133332088489156525669082869666276521599215743209319051598190183063523742624511333792196067328 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogP6) / ((1 : Rat) - (q11EdgeS005G008082P00LogY ^ 2)))) = N3.frac (1855902348949585364702990425500792296299136108668522844887803231917761141436657903062283673764804190669650174719707323466211002319297) (15352496540023398970396265341152211976968823939466365607172097671937066666044244578262834541434833138260799607871604659525799095091531761871312255666896098033664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G008082P00LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G008082P00LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G008082P00LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G008082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((557228457057 : Int) * 1099511627776 - (1114456914113 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G008082P00LogUp - q11EdgeS005G008082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1114456914113 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1114456914113 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1114456914113 : Int) = (1 : Int) * 1099511627776 * (1114456914113 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G008082P00LogUp - q11EdgeS005G008082P00LogDown) / q11EdgeS005G008082P00LogDown) = N3.frac (1) (1114456914113) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (803943221558862142898970768782936928846910585116206659576965099391259989455625472745233433496110966704102559124692172729561024597313803755 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (15352496540023398970396265341152211976968823939466365607172097671937066666044244578262834541434833138260799607871604659525799095091531761871312255666896098033664 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (5910711167909008603602562156343601611132997216694550758761257603695770666427034162631191298452410758230407849030567793917432651610239728320455218431754997742960640 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((10854123649185372882299403381917470985951930327482768238905955215567497828293257764787928412404914853097281767063565403392087559755675656 : Int) * 15352496540023398970396265341152211976968823939466365607172097671937066666044244578262834541434833138260799607871604659525799095091531761871312255666896098033664 - (1855902348949585364702990425500792296299136108668522844887803231917761141436657903062283673764804190669650174719707323466211002319297 : Int) * 803943221558862142898970768782936928846910585116206659576965099391259989455625472745233433496110966704102559124692172729561024597313803755) * (5910711167909008603602562156343601611132997216694550758761257603695770666427034162631191298452410758230407849030567793917432651610239728320455218431754997742960640 : Int) = (79801145342958774246550229327336997096001881276165418151089993804897730833630411061312804299951173315574454310374499131611272473406640401857762977703435183250623 : Int) * 803943221558862142898970768782936928846910585116206659576965099391259989455625472745233433496110966704102559124692172729561024597313803755 * 15352496540023398970396265341152211976968823939466365607172097671937066666044244578262834541434833138260799607871604659525799095091531761871312255666896098033664 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogP6) / ((1 : Rat) - (q11EdgeS005G008082P00LogY ^ 2))))) = N3.frac (79801145342958774246550229327336997096001881276165418151089993804897730833630411061312804299951173315574454310374499131611272473406640401857762977703435183250623) (5910711167909008603602562156343601611132997216694550758761257603695770666427034162631191298452410758230407849030567793917432651610239728320455218431754997742960640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G008082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5910711167909008603602562156343601611132997216694550758761257603695770666427034162631191298452410758230407849030567793917432651610239728320455218431754997742960640 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (563689343253041134224182334551201020348834726018385959507108459825112406389907280219191675038567615340271744635636119262450471077941868621869584887671947264000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((79801145342958774246550229327336997096001881276165418151089993804897730833630411061312804299951173315574454310374499131611272473406640401857762977703435183250623 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 5910711167909008603602562156343601611132997216694550758761257603695770666427034162631191298452410758230407849030567793917432651610239728320455218431754997742960640) * (563689343253041134224182334551201020348834726018385959507108459825112406389907280219191675038567615340271744635636119262450471077941868621869584887671947264000000000000000000000 : Int) = (398330109260870893308518532964475186579140495347012332572359658971077276108524521369890439120381351952733667410152778786452062094999187838297069731702971394992020528460829944463 : Int) * 5910711167909008603602562156343601611132997216694550758761257603695770666427034162631191298452410758230407849030567793917432651610239728320455218431754997742960640 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogP6) / ((1 : Rat) - (q11EdgeS005G008082P00LogY ^ 2))))) + ((q11EdgeS005G008082P00LogK : Rat) * L2.lo)) = N3.frac (398330109260870893308518532964475186579140495347012332572359658971077276108524521369890439120381351952733667410152778786452062094999187838297069731702971394992020528460829944463) (563689343253041134224182334551201020348834726018385959507108459825112406389907280219191675038567615340271744635636119262450471077941868621869584887671947264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (803943221558862142898970768782936928846910585116206659576965099391259989455625472745233433496110966704102559124692172729561024597313803755 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (15352496540023398970396265341152211976968823939466365607172097671937066666044244578262834541434833138260799607871604659525799095091531761871312255666896098033664 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5910711167909008603602562156343601611132997216694550758761257603695770666427034162631191298452410758230407849030567793917432651610239728320455218431754997742960640 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((10854123649185372882299403381917470985951930327482768238905955215567497828293257764787928412404914853097281767063565403392087559755675656 : Int) * 15352496540023398970396265341152211976968823939466365607172097671937066666044244578262834541434833138260799607871604659525799095091531761871312255666896098033664 + (1855902348949585364702990425500792296299136108668522844887803231917761141436657903062283673764804190669650174719707323466211002319297 : Int) * 803943221558862142898970768782936928846910585116206659576965099391259989455625472745233433496110966704102559124692172729561024597313803755) * (5910711167909008603602562156343601611132997216694550758761257603695770666427034162631191298452410758230407849030567793917432651610239728320455218431754997742960640 : Int) = (79801145342958774246550230756381805787182612097468045786700061955232534508393001624921292876627252221801039668332927930510499289037274936032402046685906969109313 : Int) * 803943221558862142898970768782936928846910585116206659576965099391259989455625472745233433496110966704102559124692172729561024597313803755 * 15352496540023398970396265341152211976968823939466365607172097671937066666044244578262834541434833138260799607871604659525799095091531761871312255666896098033664 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogP6) / ((1 : Rat) - (q11EdgeS005G008082P00LogY ^ 2))))) = N3.frac (79801145342958774246550230756381805787182612097468045786700061955232534508393001624921292876627252221801039668332927930510499289037274936032402046685906969109313) (5910711167909008603602562156343601611132997216694550758761257603695770666427034162631191298452410758230407849030567793917432651610239728320455218431754997742960640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5910711167909008603602562156343601611132997216694550758761257603695770666427034162631191298452410758230407849030567793917432651610239728320455218431754997742960640 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1114456914113 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (5910711167909008603602562156343601611132997216694550758761257603695770666427034162631191298452410758230407849030567793917432651610239728320455218431754997742960640 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((79801145342958774246550230756381805787182612097468045786700061955232534508393001624921292876627252221801039668332927930510499289037274936032402046685906969109313 : Int) * 1114456914113 + (1 : Int) * 5910711167909008603602562156343601611132997216694550758761257603695770666427034162631191298452410758230407849030567793917432651610239728320455218431754997742960640) * (5910711167909008603602562156343601611132997216694550758761257603695770666427034162631191298452410758230407849030567793917432651610239728320455218431754997742960640 : Int) = (79801145348262443767604226342005191004180026751770499475599131849571816884306757011205145034577179036651478137731044385633124724594109731165915298388312595702593 : Int) * 5910711167909008603602562156343601611132997216694550758761257603695770666427034162631191298452410758230407849030567793917432651610239728320455218431754997742960640 * 1114456914113 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogP6) / ((1 : Rat) - (q11EdgeS005G008082P00LogY ^ 2))))) + ((q11EdgeS005G008082P00LogUp - q11EdgeS005G008082P00LogDown) / q11EdgeS005G008082P00LogDown)) = N3.frac (79801145348262443767604226342005191004180026751770499475599131849571816884306757011205145034577179036651478137731044385633124724594109731165915298388312595702593) (5910711167909008603602562156343601611132997216694550758761257603695770666427034162631191298452410758230407849030567793917432651610239728320455218431754997742960640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G008082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5910711167909008603602562156343601611132997216694550758761257603695770666427034162631191298452410758230407849030567793917432651610239728320455218431754997742960640 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (563689343253041134224182334551201020348834726018385959507108459825112406389907280219191675038567615340271744635636119262450471077941868621869584887671947264000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((79801145348262443767604226342005191004180026751770499475599131849571816884306757011205145034577179036651478137731044385633124724594109731165915298388312595702593 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 5910711167909008603602562156343601611132997216694550758761257603695770666427034162631191298452410758230407849030567793917432651610239728320455218431754997742960640) * (563689343253041134224182334551201020348834726018385959507108459825112406389907280219191675038567615340271744635636119262450471077941868621869584887671947264000000000000000000000 : Int) = (398330109261376690649575805702224019521319289028342887814482512751954259446826905131638572913358974927483062315797096033103927110049888705303904236049353263428111495489615172977 : Int) * 5910711167909008603602562156343601611132997216694550758761257603695770666427034162631191298452410758230407849030567793917432651610239728320455218431754997742960640 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogP6) / ((1 : Rat) - (q11EdgeS005G008082P00LogY ^ 2))))) + ((q11EdgeS005G008082P00LogUp - q11EdgeS005G008082P00LogDown) / q11EdgeS005G008082P00LogDown)) + ((q11EdgeS005G008082P00LogK : Rat) * L2.hi)) = N3.frac (398330109261376690649575805702224019521319289028342887814482512751954259446826905131638572913358974927483062315797096033103927110049888705303904236049353263428111495489615172977) (563689343253041134224182334551201020348834726018385959507108459825112406389907280219191675038567615340271744635636119262450471077941868621869584887671947264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (563689343253041134224182334551201020348834726018385959507108459825112406389907280219191675038567615340271744635636119262450471077941868621869584887671947264000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (776968009184 : Int) * 563689343253041134224182334551201020348834726018385959507108459825112406389907280219191675038567615340271744635636119262450471077941868621869584887671947264000000000000000000000 ≤ (398330109260870893308518532964475186579140495347012332572359658971077276108524521369890439120381351952733667410152778786452062094999187838297069731702971394992020528460829944463 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (398330109260870893308518532964475186579140495347012332572359658971077276108524521369890439120381351952733667410152778786452062094999187838297069731702971394992020528460829944463 : Int) * 1099511627776 < ((776968009184 : Int)+1) * 563689343253041134224182334551201020348834726018385959507108459825112406389907280219191675038567615340271744635636119262450471077941868621869584887671947264000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogP6) / ((1 : Rat) - (q11EdgeS005G008082P00LogY ^ 2))))) + ((q11EdgeS005G008082P00LogK : Rat) * L2.lo))) = N3.frac (776968009184) 1099511627776 := root129_rdn_cert (776968009184 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (563689343253041134224182334551201020348834726018385959507108459825112406389907280219191675038567615340271744635636119262450471077941868621869584887671947264000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((776968009186 : Int)-1) * 563689343253041134224182334551201020348834726018385959507108459825112406389907280219191675038567615340271744635636119262450471077941868621869584887671947264000000000000000000000 < (398330109261376690649575805702224019521319289028342887814482512751954259446826905131638572913358974927483062315797096033103927110049888705303904236049353263428111495489615172977 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (398330109261376690649575805702224019521319289028342887814482512751954259446826905131638572913358974927483062315797096033103927110049888705303904236049353263428111495489615172977 : Int) * 1099511627776 ≤ (776968009186 : Int) * 563689343253041134224182334551201020348834726018385959507108459825112406389907280219191675038567615340271744635636119262450471077941868621869584887671947264000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogP6) / ((1 : Rat) - (q11EdgeS005G008082P00LogY ^ 2))))) + ((q11EdgeS005G008082P00LogUp - q11EdgeS005G008082P00LogDown) / q11EdgeS005G008082P00LogDown)) + ((q11EdgeS005G008082P00LogK : Rat) * L2.hi))) = N3.frac (776968009186) 1099511627776 := root129_rup_cert (776968009186 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G008082P00LogPositive.lo = N3.frac (24280250287) (34359738368) := by simp only [q11EdgeS005G008082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G008082P00LogPositive.hi = N3.frac (388484004593) (549755813888) := by simp only [q11EdgeS005G008082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (776968009184 : Int) * 34359738368 = (24280250287 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogP6) / ((1 : Rat) - (q11EdgeS005G008082P00LogY ^ 2))))) + ((q11EdgeS005G008082P00LogK : Rat) * L2.lo))) = q11EdgeS005G008082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (776968009186 : Int) * 549755813888 = (388484004593 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082P00LogY * q11EdgeS005G008082P00LogP6) / ((1 : Rat) - (q11EdgeS005G008082P00LogY ^ 2))))) + ((q11EdgeS005G008082P00LogUp - q11EdgeS005G008082P00LogDown) / q11EdgeS005G008082P00LogDown)) + ((q11EdgeS005G008082P00LogK : Rat) * L2.hi))) = q11EdgeS005G008082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G008082P00LogValue : QI := ⟨((24280250287 : Rat) / 34359738368), ((388484004593 : Rat) / 549755813888)⟩
theorem q11EdgeS005G008082P00LogValue_exact : logI q11EdgeS005G008082P00LogArgument = q11EdgeS005G008082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G008082P00LogArgument q11EdgeS005G008082P00LogK q11EdgeS005G008082P00LogPositive q11EdgeS005G008082P00LogValue q11EdgeS005G008082P00LogK_exact q11EdgeS005G008082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P00LogArgument = N3.frac (13315443391397295815615813304774646456914481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (6568439143957869066222210014274762025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 6568439143957869066222210014274762025000000 < (13315443391397295815615813304774646456914481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G008082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082P00LogPositive.lo = N3.frac (24280250287) (34359738368) := by simp only [q11EdgeS005G008082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G008082P00LogPositive.hi = N3.frac (388484004593) (549755813888) := by simp only [q11EdgeS005G008082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G008082P00LogValue.lo = N3.frac (24280250287) (34359738368) := by simp only [q11EdgeS005G008082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G008082P00LogValue.hi = N3.frac (388484004593) (549755813888) := by simp only [q11EdgeS005G008082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (24280250287 : Int) * 34359738368 = (24280250287 : Int) * 34359738368 := by decide +kernel
  have hBridge16 : q11EdgeS005G008082P00LogPositive.lo = q11EdgeS005G008082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (388484004593 : Int) * 549755813888 = (388484004593 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G008082P00LogPositive.hi = q11EdgeS005G008082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G008082P00AtanMagnitude : Rat := ((2170078768057786429191 : Rat) / 2933632821575000000000)
def q11EdgeS005G008082P00AtanReduced : Rat := ((2170078768057786429191 : Rat) / 2933632821575000000000)
def q11EdgeS005G008082P00AtanRatio : Rat := ((-120583392493854283236 : Rat) / 18244767590473359287573)
def q11EdgeS005G008082P00AtanDown : Rat := ((-7266896743 : Rat) / 1099511627776)
def q11EdgeS005G008082P00AtanUp : Rat := ((-3633448371 : Rat) / 549755813888)
def q11EdgeS005G008082P00AtanIndex : Nat := 3
theorem q11EdgeS005G008082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G008082P00AtanArgument = q11EdgeS005G008082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G008082P00AtanArgument = N3.frac (2170078768057786429191) (2933632821575000000000) := by simp only [q11EdgeS005G008082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 2933632821575000000000 ≤ (2170078768057786429191 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G008082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G008082P00AtanMagnitude = N3.frac (2170078768057786429191) (2933632821575000000000) := by simp only [q11EdgeS005G008082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2170078768057786429191 : Int) * 2933632821575000000000 = (2170078768057786429191 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G008082P00AtanArgument = q11EdgeS005G008082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G008082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G008082P00AtanMagnitude = q11EdgeS005G008082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G008082P00AtanMagnitude = N3.frac (2170078768057786429191) (2933632821575000000000) := by simp only [q11EdgeS005G008082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (2170078768057786429191 : Int) * 1 ≤ (1 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G008082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G008082P00AtanReduced = N3.frac (2170078768057786429191) (2933632821575000000000) := by simp only [q11EdgeS005G008082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2170078768057786429191 : Int) * 2933632821575000000000 = (2170078768057786429191 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G008082P00AtanMagnitude = q11EdgeS005G008082P00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G008082P00AtanIndex_exact : atIdx q11EdgeS005G008082P00AtanReduced = q11EdgeS005G008082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G008082P00AtanReduced = N3.frac (2170078768057786429191) (2933632821575000000000) := by simp only [q11EdgeS005G008082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 2933632821575000000000 ≤ (2170078768057786429191 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G008082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (3 : Int) * 2933632821575000000000 ≤ (2170078768057786429191 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G008082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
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
  have hInt36 : (5 : Int) * 2933632821575000000000 ≤ (2170078768057786429191 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G008082P00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G008082P00AtanIndex]
theorem q11EdgeS005G008082P00AtanRatio_exact : (q11EdgeS005G008082P00AtanReduced - (q11EdgeS005G008082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G008082P00AtanReduced * ((q11EdgeS005G008082P00AtanIndex : Rat) / 4)) = q11EdgeS005G008082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G008082P00AtanReduced = N3.frac (2170078768057786429191) (2933632821575000000000) := by simp only [q11EdgeS005G008082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G008082P00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G008082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G008082P00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G008082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((2170078768057786429191 : Int) * 4 - (3 : Int) * 2933632821575000000000) * (2933632821575000000000 : Int) = (-30145848123463570809 : Int) * 2933632821575000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G008082P00AtanReduced - ((q11EdgeS005G008082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-30145848123463570809) (2933632821575000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11734531286300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2170078768057786429191 : Int) * (3 : Int) * (11734531286300000000000 : Int) = (6510236304173359287573 : Int) * 2933632821575000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082P00AtanReduced * ((q11EdgeS005G008082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (6510236304173359287573) (11734531286300000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11734531286300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11734531286300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 11734531286300000000000 + (6510236304173359287573 : Int) * 1) * (11734531286300000000000 : Int) = (18244767590473359287573 : Int) * 1 * 11734531286300000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G008082P00AtanReduced * ((q11EdgeS005G008082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (18244767590473359287573) (11734531286300000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (11734531286300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18244767590473359287573 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (18244767590473359287573 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-30145848123463570809 : Int) * 11734531286300000000000 * (18244767590473359287573 : Int) = (-120583392493854283236 : Int) * 2933632821575000000000 * (18244767590473359287573 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G008082P00AtanReduced - ((q11EdgeS005G008082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G008082P00AtanReduced * ((q11EdgeS005G008082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-120583392493854283236) (18244767590473359287573) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G008082P00AtanRatio = N3.frac (-120583392493854283236) (18244767590473359287573) := by simp only [q11EdgeS005G008082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (18244767590473359287573 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (18244767590473359287573 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-120583392493854283236 : Int) * 18244767590473359287573 = (-120583392493854283236 : Int) * 18244767590473359287573 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G008082P00AtanReduced - ((q11EdgeS005G008082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G008082P00AtanReduced * ((q11EdgeS005G008082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G008082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G008082P00AtanDown_exact : rdn q11EdgeS005G008082P00AtanRatio = q11EdgeS005G008082P00AtanDown := by
  have hBridge1 : q11EdgeS005G008082P00AtanRatio = N3.frac (-120583392493854283236) (18244767590473359287573) := by simp only [q11EdgeS005G008082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (18244767590473359287573 : Nat) := by decide +kernel
  have hInt3 : (-7266896743 : Int) * 18244767590473359287573 ≤ (-120583392493854283236 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-120583392493854283236 : Int) * 1099511627776 < ((-7266896743 : Int)+1) * 18244767590473359287573 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G008082P00AtanRatio) = N3.frac (-7266896743) 1099511627776 := root129_rdn_cert (-7266896743 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G008082P00AtanDown = N3.frac (-7266896743) (1099511627776) := by simp only [q11EdgeS005G008082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-7266896743 : Int) * 1099511627776 = (-7266896743 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G008082P00AtanRatio) = q11EdgeS005G008082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G008082P00AtanUp_exact : rup q11EdgeS005G008082P00AtanRatio = q11EdgeS005G008082P00AtanUp := by
  have hBridge1 : q11EdgeS005G008082P00AtanRatio = N3.frac (-120583392493854283236) (18244767590473359287573) := by simp only [q11EdgeS005G008082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (18244767590473359287573 : Nat) := by decide +kernel
  have hInt3 : ((-7266896742 : Int)-1) * 18244767590473359287573 < (-120583392493854283236 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-120583392493854283236 : Int) * 1099511627776 ≤ (-7266896742 : Int) * 18244767590473359287573 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G008082P00AtanRatio) = N3.frac (-7266896742) 1099511627776 := root129_rup_cert (-7266896742 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G008082P00AtanUp = N3.frac (-3633448371) (549755813888) := by simp only [q11EdgeS005G008082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-7266896742 : Int) * 549755813888 = (-3633448371 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G008082P00AtanRatio) = q11EdgeS005G008082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G008082P00AtanH0 : Rat := ((8947365550737964277123748627414312624018117754585781722580270138064026443128323351803677116928874816516127316416485754276533 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G008082P00AtanH1 : Rat := ((2467000369329025960545781791843292834512580321435118455722809549393457489360031599985130502901214843 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G008082P00AtanH2 : Rat := ((1224386813748151512252600688270283936767145630136186204398409709732594384213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G008082P00AtanH3 : Rat := ((144683746537643649209995235714691750369027960479839 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G008082P00AtanH4 : Rat := ((13297708745666460105695495 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G008082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G008082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G008082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G008082P00AtanP1 : Rat := ((52807788273424008049 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G008082P00AtanP2 : Rat := ((2788662502330778177084459401579616786401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G008082P00AtanP3 : Rat := ((147263098989120518333737763724798043147824154507242537741649 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G008082P00AtanP4 : Rat := ((7776638551905757401940109442688191782309590983047829316467902430679822458532801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G008082P00AtanP5 : Rat := ((410667082127985914871527604303789994217064085082974625162989405941922682724185386697951549354515249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G008082P00AtanP6 : Rat := ((21686420323879508628743441800213622091221108607487880267862684738654966608856040401156783872053660074480210197069239201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G008082P00AtanH6_exact : hsum (-q11EdgeS005G008082P00AtanDown ^ 2) 6 0 = q11EdgeS005G008082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G008082P00AtanDown = N3.frac (-7266896743) (1099511627776) := by simp only [q11EdgeS005G008082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7266896743 : Int) * (-7266896743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (52807788273424008049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P00AtanDown * q11EdgeS005G008082P00AtanDown) = N3.frac (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P00AtanDown ^ 2) = (q11EdgeS005G008082P00AtanDown * q11EdgeS005G008082P00AtanDown) := pow_two q11EdgeS005G008082P00AtanDown
  have hBridge8 : (q11EdgeS005G008082P00AtanDown ^ 2) = N3.frac (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P00AtanDown ^ 2)) = N3.frac (-52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G008082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G008082P00AtanH5_exact : hsum (-q11EdgeS005G008082P00AtanDown ^ 2) 5 1 = q11EdgeS005G008082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G008082P00AtanDown = N3.frac (-7266896743) (1099511627776) := by simp only [q11EdgeS005G008082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7266896743 : Int) * (-7266896743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (52807788273424008049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P00AtanDown * q11EdgeS005G008082P00AtanDown) = N3.frac (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P00AtanDown ^ 2) = (q11EdgeS005G008082P00AtanDown * q11EdgeS005G008082P00AtanDown) := pow_two q11EdgeS005G008082P00AtanDown
  have hBridge8 : (q11EdgeS005G008082P00AtanDown ^ 2) = N3.frac (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P00AtanDown ^ 2)) = N3.frac (-52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-52807788273424008049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P00AtanDown ^ 2)) * q11EdgeS005G008082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G008082P00AtanDown ^ 2)) * q11EdgeS005G008082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G008082P00AtanDown ^ 2)) * q11EdgeS005G008082P00AtanH6)) = q11EdgeS005G008082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P00AtanDown ^ 2) 5 0 q11EdgeS005G008082P00AtanH6 q11EdgeS005G008082P00AtanH5 q11EdgeS005G008082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_782ea66fd40eb2ab : q11EdgeS005G008082P00AtanH4 = N3.frac (13297708745666460105695495) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G008082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P00AtanH4_exact : hsum (-q11EdgeS005G008082P00AtanDown ^ 2) 4 2 = q11EdgeS005G008082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G008082P00AtanDown = N3.frac (-7266896743) (1099511627776) := by simp only [q11EdgeS005G008082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7266896743 : Int) * (-7266896743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (52807788273424008049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P00AtanDown * q11EdgeS005G008082P00AtanDown) = N3.frac (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P00AtanDown ^ 2) = (q11EdgeS005G008082P00AtanDown * q11EdgeS005G008082P00AtanDown) := pow_two q11EdgeS005G008082P00AtanDown
  have hBridge8 : (q11EdgeS005G008082P00AtanDown ^ 2) = N3.frac (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P00AtanDown ^ 2)) = N3.frac (-52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P00AtanH4 = N3.frac (13297708745666460105695495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_782ea66fd40eb2ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-52807788273424008049 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-52807788273424008049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P00AtanDown ^ 2)) * q11EdgeS005G008082P00AtanH5) = N3.frac (-52807788273424008049) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-52807788273424008049 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297708745666460105695495 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G008082P00AtanDown ^ 2)) * q11EdgeS005G008082P00AtanH5)) = N3.frac (13297708745666460105695495) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297708745666460105695495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297708745666460105695495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G008082P00AtanDown ^ 2)) * q11EdgeS005G008082P00AtanH5)) = q11EdgeS005G008082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P00AtanDown ^ 2) 4 1 q11EdgeS005G008082P00AtanH5 q11EdgeS005G008082P00AtanH4 q11EdgeS005G008082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6d90d310133cdd06 : q11EdgeS005G008082P00AtanH3 = N3.frac (144683746537643649209995235714691750369027960479839) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G008082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P00AtanH3_exact : hsum (-q11EdgeS005G008082P00AtanDown ^ 2) 3 3 = q11EdgeS005G008082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G008082P00AtanDown = N3.frac (-7266896743) (1099511627776) := by simp only [q11EdgeS005G008082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7266896743 : Int) * (-7266896743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (52807788273424008049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P00AtanDown * q11EdgeS005G008082P00AtanDown) = N3.frac (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P00AtanDown ^ 2) = (q11EdgeS005G008082P00AtanDown * q11EdgeS005G008082P00AtanDown) := pow_two q11EdgeS005G008082P00AtanDown
  have hBridge8 : (q11EdgeS005G008082P00AtanDown ^ 2) = N3.frac (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P00AtanDown ^ 2)) = N3.frac (-52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P00AtanH3 = N3.frac (144683746537643649209995235714691750369027960479839) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6d90d310133cdd06
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P00AtanH4 = N3.frac (13297708745666460105695495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_782ea66fd40eb2ab
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-52807788273424008049 : Int) * (13297708745666460105695495 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-702222587962813167080389174324082415623039255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P00AtanDown ^ 2)) * q11EdgeS005G008082P00AtanH4) = N3.frac (-702222587962813167080389174324082415623039255) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-702222587962813167080389174324082415623039255 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144683746537643649209995235714691750369027960479839 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G008082P00AtanDown ^ 2)) * q11EdgeS005G008082P00AtanH4)) = N3.frac (144683746537643649209995235714691750369027960479839) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144683746537643649209995235714691750369027960479839 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144683746537643649209995235714691750369027960479839 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G008082P00AtanDown ^ 2)) * q11EdgeS005G008082P00AtanH4)) = q11EdgeS005G008082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P00AtanDown ^ 2) 3 2 q11EdgeS005G008082P00AtanH4 q11EdgeS005G008082P00AtanH3 q11EdgeS005G008082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_963d838048f57766 : q11EdgeS005G008082P00AtanH2 = N3.frac (1224386813748151512252600688270283936767145630136186204398409709732594384213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G008082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P00AtanH2_exact : hsum (-q11EdgeS005G008082P00AtanDown ^ 2) 2 4 = q11EdgeS005G008082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G008082P00AtanDown = N3.frac (-7266896743) (1099511627776) := by simp only [q11EdgeS005G008082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7266896743 : Int) * (-7266896743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (52807788273424008049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P00AtanDown * q11EdgeS005G008082P00AtanDown) = N3.frac (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P00AtanDown ^ 2) = (q11EdgeS005G008082P00AtanDown * q11EdgeS005G008082P00AtanDown) := pow_two q11EdgeS005G008082P00AtanDown
  have hBridge8 : (q11EdgeS005G008082P00AtanDown ^ 2) = N3.frac (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P00AtanDown ^ 2)) = N3.frac (-52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P00AtanH2 = N3.frac (1224386813748151512252600688270283936767145630136186204398409709732594384213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_963d838048f57766
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P00AtanH3 = N3.frac (144683746537643649209995235714691750369027960479839) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6d90d310133cdd06
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-52807788273424008049 : Int) * (144683746537643649209995235714691750369027960479839 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-7640428653765629724895948911718940260142079723546715972677552638224111 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P00AtanDown ^ 2)) * q11EdgeS005G008082P00AtanH3) = N3.frac (-7640428653765629724895948911718940260142079723546715972677552638224111) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-7640428653765629724895948911718940260142079723546715972677552638224111 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224386813748151512252600688270283936767145630136186204398409709732594384213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G008082P00AtanDown ^ 2)) * q11EdgeS005G008082P00AtanH3)) = N3.frac (1224386813748151512252600688270283936767145630136186204398409709732594384213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224386813748151512252600688270283936767145630136186204398409709732594384213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224386813748151512252600688270283936767145630136186204398409709732594384213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G008082P00AtanDown ^ 2)) * q11EdgeS005G008082P00AtanH3)) = q11EdgeS005G008082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P00AtanDown ^ 2) 2 3 q11EdgeS005G008082P00AtanH3 q11EdgeS005G008082P00AtanH2 q11EdgeS005G008082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_649c581a6e6373b7 : q11EdgeS005G008082P00AtanH1 = N3.frac (2467000369329025960545781791843292834512580321435118455722809549393457489360031599985130502901214843) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G008082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P00AtanH1_exact : hsum (-q11EdgeS005G008082P00AtanDown ^ 2) 1 5 = q11EdgeS005G008082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G008082P00AtanDown = N3.frac (-7266896743) (1099511627776) := by simp only [q11EdgeS005G008082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7266896743 : Int) * (-7266896743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (52807788273424008049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P00AtanDown * q11EdgeS005G008082P00AtanDown) = N3.frac (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P00AtanDown ^ 2) = (q11EdgeS005G008082P00AtanDown * q11EdgeS005G008082P00AtanDown) := pow_two q11EdgeS005G008082P00AtanDown
  have hBridge8 : (q11EdgeS005G008082P00AtanDown ^ 2) = N3.frac (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P00AtanDown ^ 2)) = N3.frac (-52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P00AtanH1 = N3.frac (2467000369329025960545781791843292834512580321435118455722809549393457489360031599985130502901214843) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_649c581a6e6373b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P00AtanH2 = N3.frac (1224386813748151512252600688270283936767145630136186204398409709732594384213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_963d838048f57766
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-52807788273424008049 : Int) * (1224386813748151512252600688270283936767145630136186204398409709732594384213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-64657159625184620468278782539857853543401886815493566023507641206293916608235291390707510530437 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P00AtanDown ^ 2)) * q11EdgeS005G008082P00AtanH2) = N3.frac (-64657159625184620468278782539857853543401886815493566023507641206293916608235291390707510530437) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-64657159625184620468278782539857853543401886815493566023507641206293916608235291390707510530437 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467000369329025960545781791843292834512580321435118455722809549393457489360031599985130502901214843 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G008082P00AtanDown ^ 2)) * q11EdgeS005G008082P00AtanH2)) = N3.frac (2467000369329025960545781791843292834512580321435118455722809549393457489360031599985130502901214843) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467000369329025960545781791843292834512580321435118455722809549393457489360031599985130502901214843 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467000369329025960545781791843292834512580321435118455722809549393457489360031599985130502901214843 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G008082P00AtanDown ^ 2)) * q11EdgeS005G008082P00AtanH2)) = q11EdgeS005G008082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P00AtanDown ^ 2) 1 4 q11EdgeS005G008082P00AtanH2 q11EdgeS005G008082P00AtanH1 q11EdgeS005G008082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8721e75698469edb : q11EdgeS005G008082P00AtanH0 = N3.frac (8947365550737964277123748627414312624018117754585781722580270138064026443128323351803677116928874816516127316416485754276533) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G008082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P00AtanH0_exact : hsum (-q11EdgeS005G008082P00AtanDown ^ 2) 0 6 = q11EdgeS005G008082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G008082P00AtanDown = N3.frac (-7266896743) (1099511627776) := by simp only [q11EdgeS005G008082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7266896743 : Int) * (-7266896743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (52807788273424008049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P00AtanDown * q11EdgeS005G008082P00AtanDown) = N3.frac (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P00AtanDown ^ 2) = (q11EdgeS005G008082P00AtanDown * q11EdgeS005G008082P00AtanDown) := pow_two q11EdgeS005G008082P00AtanDown
  have hBridge8 : (q11EdgeS005G008082P00AtanDown ^ 2) = N3.frac (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P00AtanDown ^ 2)) = N3.frac (-52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P00AtanH0 = N3.frac (8947365550737964277123748627414312624018117754585781722580270138064026443128323351803677116928874816516127316416485754276533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8721e75698469edb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P00AtanH1 = N3.frac (2467000369329025960545781791843292834512580321435118455722809549393457489360031599985130502901214843) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_649c581a6e6373b7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-52807788273424008049 : Int) * (2467000369329025960545781791843292834512580321435118455722809549393457489360031599985130502901214843 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-130276833173986034011303576123520534312817567477749377964532349317567160031387588044032186802769409277174469084310271307 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P00AtanDown ^ 2)) * q11EdgeS005G008082P00AtanH1) = N3.frac (-130276833173986034011303576123520534312817567477749377964532349317567160031387588044032186802769409277174469084310271307) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-130276833173986034011303576123520534312817567477749377964532349317567160031387588044032186802769409277174469084310271307 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947365550737964277123748627414312624018117754585781722580270138064026443128323351803677116928874816516127316416485754276533 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G008082P00AtanDown ^ 2)) * q11EdgeS005G008082P00AtanH1)) = N3.frac (8947365550737964277123748627414312624018117754585781722580270138064026443128323351803677116928874816516127316416485754276533) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947365550737964277123748627414312624018117754585781722580270138064026443128323351803677116928874816516127316416485754276533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947365550737964277123748627414312624018117754585781722580270138064026443128323351803677116928874816516127316416485754276533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G008082P00AtanDown ^ 2)) * q11EdgeS005G008082P00AtanH1)) = q11EdgeS005G008082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P00AtanDown ^ 2) 0 5 q11EdgeS005G008082P00AtanH1 q11EdgeS005G008082P00AtanH0 q11EdgeS005G008082P00AtanH1_exact hBridge33
theorem q11EdgeS005G008082P00AtanP0_exact : (q11EdgeS005G008082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G008082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G008082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G008082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7cdd239d90673e98 : q11EdgeS005G008082P00AtanP1 = N3.frac (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G008082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P00AtanP1_exact : (q11EdgeS005G008082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G008082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G008082P00AtanP1 = N3.frac (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7cdd239d90673e98
  have hBridge2 : q11EdgeS005G008082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P00AtanDown = N3.frac (-7266896743) (1099511627776) := by simp only [q11EdgeS005G008082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7266896743 : Int) * (-7266896743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (52807788273424008049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082P00AtanDown * q11EdgeS005G008082P00AtanDown) = N3.frac (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P00AtanDown ^ 2) = (q11EdgeS005G008082P00AtanDown * q11EdgeS005G008082P00AtanDown) := pow_two q11EdgeS005G008082P00AtanDown
  have hBridge10 : (q11EdgeS005G008082P00AtanDown ^ 2) = N3.frac (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (52807788273424008049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (52807788273424008049 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P00AtanP0 * (q11EdgeS005G008082P00AtanDown ^ 2)) = N3.frac (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52807788273424008049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (52807788273424008049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P00AtanP0 * (q11EdgeS005G008082P00AtanDown ^ 2)) = q11EdgeS005G008082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P00AtanDown ^ 2) 0 q11EdgeS005G008082P00AtanP0 q11EdgeS005G008082P00AtanP1 q11EdgeS005G008082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0dbe27802085217c : q11EdgeS005G008082P00AtanP2 = N3.frac (2788662502330778177084459401579616786401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G008082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P00AtanP2_exact : (q11EdgeS005G008082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G008082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G008082P00AtanP2 = N3.frac (2788662502330778177084459401579616786401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0dbe27802085217c
  have hBridge2 : q11EdgeS005G008082P00AtanP1 = N3.frac (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7cdd239d90673e98
  have hBridge3 : q11EdgeS005G008082P00AtanDown = N3.frac (-7266896743) (1099511627776) := by simp only [q11EdgeS005G008082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7266896743 : Int) * (-7266896743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (52807788273424008049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082P00AtanDown * q11EdgeS005G008082P00AtanDown) = N3.frac (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P00AtanDown ^ 2) = (q11EdgeS005G008082P00AtanDown * q11EdgeS005G008082P00AtanDown) := pow_two q11EdgeS005G008082P00AtanDown
  have hBridge10 : (q11EdgeS005G008082P00AtanDown ^ 2) = N3.frac (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52807788273424008049 : Int) * (52807788273424008049 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2788662502330778177084459401579616786401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P00AtanP1 * (q11EdgeS005G008082P00AtanDown ^ 2)) = N3.frac (2788662502330778177084459401579616786401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2788662502330778177084459401579616786401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2788662502330778177084459401579616786401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P00AtanP1 * (q11EdgeS005G008082P00AtanDown ^ 2)) = q11EdgeS005G008082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P00AtanDown ^ 2) 1 q11EdgeS005G008082P00AtanP1 q11EdgeS005G008082P00AtanP2 q11EdgeS005G008082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a453fb1b3e0d5ae2 : q11EdgeS005G008082P00AtanP3 = N3.frac (147263098989120518333737763724798043147824154507242537741649) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G008082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P00AtanP3_exact : (q11EdgeS005G008082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G008082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G008082P00AtanP3 = N3.frac (147263098989120518333737763724798043147824154507242537741649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a453fb1b3e0d5ae2
  have hBridge2 : q11EdgeS005G008082P00AtanP2 = N3.frac (2788662502330778177084459401579616786401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0dbe27802085217c
  have hBridge3 : q11EdgeS005G008082P00AtanDown = N3.frac (-7266896743) (1099511627776) := by simp only [q11EdgeS005G008082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7266896743 : Int) * (-7266896743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (52807788273424008049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082P00AtanDown * q11EdgeS005G008082P00AtanDown) = N3.frac (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P00AtanDown ^ 2) = (q11EdgeS005G008082P00AtanDown * q11EdgeS005G008082P00AtanDown) := pow_two q11EdgeS005G008082P00AtanDown
  have hBridge10 : (q11EdgeS005G008082P00AtanDown ^ 2) = N3.frac (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2788662502330778177084459401579616786401 : Int) * (52807788273424008049 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (147263098989120518333737763724798043147824154507242537741649 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P00AtanP2 * (q11EdgeS005G008082P00AtanDown ^ 2)) = N3.frac (147263098989120518333737763724798043147824154507242537741649) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (147263098989120518333737763724798043147824154507242537741649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (147263098989120518333737763724798043147824154507242537741649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P00AtanP2 * (q11EdgeS005G008082P00AtanDown ^ 2)) = q11EdgeS005G008082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P00AtanDown ^ 2) 2 q11EdgeS005G008082P00AtanP2 q11EdgeS005G008082P00AtanP3 q11EdgeS005G008082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_50cc88a56076a078 : q11EdgeS005G008082P00AtanP4 = N3.frac (7776638551905757401940109442688191782309590983047829316467902430679822458532801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G008082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P00AtanP4_exact : (q11EdgeS005G008082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G008082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G008082P00AtanP4 = N3.frac (7776638551905757401940109442688191782309590983047829316467902430679822458532801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_50cc88a56076a078
  have hBridge2 : q11EdgeS005G008082P00AtanP3 = N3.frac (147263098989120518333737763724798043147824154507242537741649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a453fb1b3e0d5ae2
  have hBridge3 : q11EdgeS005G008082P00AtanDown = N3.frac (-7266896743) (1099511627776) := by simp only [q11EdgeS005G008082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7266896743 : Int) * (-7266896743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (52807788273424008049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082P00AtanDown * q11EdgeS005G008082P00AtanDown) = N3.frac (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P00AtanDown ^ 2) = (q11EdgeS005G008082P00AtanDown * q11EdgeS005G008082P00AtanDown) := pow_two q11EdgeS005G008082P00AtanDown
  have hBridge10 : (q11EdgeS005G008082P00AtanDown ^ 2) = N3.frac (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (147263098989120518333737763724798043147824154507242537741649 : Int) * (52807788273424008049 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (7776638551905757401940109442688191782309590983047829316467902430679822458532801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P00AtanP3 * (q11EdgeS005G008082P00AtanDown ^ 2)) = N3.frac (7776638551905757401940109442688191782309590983047829316467902430679822458532801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7776638551905757401940109442688191782309590983047829316467902430679822458532801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (7776638551905757401940109442688191782309590983047829316467902430679822458532801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P00AtanP3 * (q11EdgeS005G008082P00AtanDown ^ 2)) = q11EdgeS005G008082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P00AtanDown ^ 2) 3 q11EdgeS005G008082P00AtanP3 q11EdgeS005G008082P00AtanP4 q11EdgeS005G008082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3c6c88b52bf2c0b6 : q11EdgeS005G008082P00AtanP5 = N3.frac (410667082127985914871527604303789994217064085082974625162989405941922682724185386697951549354515249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G008082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P00AtanP5_exact : (q11EdgeS005G008082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G008082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G008082P00AtanP5 = N3.frac (410667082127985914871527604303789994217064085082974625162989405941922682724185386697951549354515249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3c6c88b52bf2c0b6
  have hBridge2 : q11EdgeS005G008082P00AtanP4 = N3.frac (7776638551905757401940109442688191782309590983047829316467902430679822458532801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_50cc88a56076a078
  have hBridge3 : q11EdgeS005G008082P00AtanDown = N3.frac (-7266896743) (1099511627776) := by simp only [q11EdgeS005G008082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7266896743 : Int) * (-7266896743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (52807788273424008049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082P00AtanDown * q11EdgeS005G008082P00AtanDown) = N3.frac (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P00AtanDown ^ 2) = (q11EdgeS005G008082P00AtanDown * q11EdgeS005G008082P00AtanDown) := pow_two q11EdgeS005G008082P00AtanDown
  have hBridge10 : (q11EdgeS005G008082P00AtanDown ^ 2) = N3.frac (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7776638551905757401940109442688191782309590983047829316467902430679822458532801 : Int) * (52807788273424008049 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (410667082127985914871527604303789994217064085082974625162989405941922682724185386697951549354515249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P00AtanP4 * (q11EdgeS005G008082P00AtanDown ^ 2)) = N3.frac (410667082127985914871527604303789994217064085082974625162989405941922682724185386697951549354515249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (410667082127985914871527604303789994217064085082974625162989405941922682724185386697951549354515249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (410667082127985914871527604303789994217064085082974625162989405941922682724185386697951549354515249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P00AtanP4 * (q11EdgeS005G008082P00AtanDown ^ 2)) = q11EdgeS005G008082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P00AtanDown ^ 2) 4 q11EdgeS005G008082P00AtanP4 q11EdgeS005G008082P00AtanP5 q11EdgeS005G008082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f903ca93f0020b2e : q11EdgeS005G008082P00AtanP6 = N3.frac (21686420323879508628743441800213622091221108607487880267862684738654966608856040401156783872053660074480210197069239201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G008082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P00AtanP6_exact : (q11EdgeS005G008082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G008082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G008082P00AtanP6 = N3.frac (21686420323879508628743441800213622091221108607487880267862684738654966608856040401156783872053660074480210197069239201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f903ca93f0020b2e
  have hBridge2 : q11EdgeS005G008082P00AtanP5 = N3.frac (410667082127985914871527604303789994217064085082974625162989405941922682724185386697951549354515249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3c6c88b52bf2c0b6
  have hBridge3 : q11EdgeS005G008082P00AtanDown = N3.frac (-7266896743) (1099511627776) := by simp only [q11EdgeS005G008082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7266896743 : Int) * (-7266896743 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (52807788273424008049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082P00AtanDown * q11EdgeS005G008082P00AtanDown) = N3.frac (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P00AtanDown ^ 2) = (q11EdgeS005G008082P00AtanDown * q11EdgeS005G008082P00AtanDown) := pow_two q11EdgeS005G008082P00AtanDown
  have hBridge10 : (q11EdgeS005G008082P00AtanDown ^ 2) = N3.frac (52807788273424008049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (410667082127985914871527604303789994217064085082974625162989405941922682724185386697951549354515249 : Int) * (52807788273424008049 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (21686420323879508628743441800213622091221108607487880267862684738654966608856040401156783872053660074480210197069239201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P00AtanP5 * (q11EdgeS005G008082P00AtanDown ^ 2)) = N3.frac (21686420323879508628743441800213622091221108607487880267862684738654966608856040401156783872053660074480210197069239201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21686420323879508628743441800213622091221108607487880267862684738654966608856040401156783872053660074480210197069239201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (21686420323879508628743441800213622091221108607487880267862684738654966608856040401156783872053660074480210197069239201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P00AtanP5 * (q11EdgeS005G008082P00AtanDown ^ 2)) = q11EdgeS005G008082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P00AtanDown ^ 2) 5 q11EdgeS005G008082P00AtanP5 q11EdgeS005G008082P00AtanP6 q11EdgeS005G008082P00AtanP5_exact hBridge19
def q11EdgeS005G008082P00AtanSeries : QI := ⟨((-1021850062369491460004200535387180535791915189225431717584577050398205763880463764513924257933640370855729556128379531705857333287996169273786358895654533059967 : Rat) / (45045 * 2 ^ 520)), ((-1021850062228872296555216664232477156448703998778899248382197205250787304018200502802386108276247831902093435704479589758874591122537933298980569592055373245057 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G008082P00AtanShifted : QI := ⟨((9390964906841742503164410265568306069915352028299393813679759265506431921601111200577509345381398045844009392804179442527553319758441469663777769964768405536187048925195794609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((9390964906855152991636738096498538598282288812203835947386646577603494610041944298509470838492576086099323883115868585914533271458535012106094480368050835987120381230358857551 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G008082P00AtanPositive : QI := ⟨((9390964906841742503164410265568306069915352028299393813679759265506431921601111200577509345381398045844009392804179442527553319758441469663777769964768405536187048925195794609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((9390964906855152991636738096498538598282288812203835947386646577603494610041944298509470838492576086099323883115868585914533271458535012106094480368050835987120381230358857551 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G008082P00AtanValue : QI := ⟨((700270160669 : Rat) / 1099511627776), ((700270160671 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3870691576be2c1b : q11EdgeS005G008082P00AtanSeries.lo = N3.frac (-1021850062369491460004200535387180535791915189225431717584577050398205763880463764513924257933640370855729556128379531705857333287996169273786358895654533059967) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ac2cd9c5d9082f2a : q11EdgeS005G008082P00AtanSeries.hi = N3.frac (-1021850062228872296555216664232477156448703998778899248382197205250787304018200502802386108276247831902093435704479589758874591122537933298980569592055373245057) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P00AtanSeries_exact : atser q11EdgeS005G008082P00AtanRatio = q11EdgeS005G008082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G008082P00AtanRatio q11EdgeS005G008082P00AtanDown q11EdgeS005G008082P00AtanUp q11EdgeS005G008082P00AtanH0 q11EdgeS005G008082P00AtanP6 q11EdgeS005G008082P00AtanSeries
    q11EdgeS005G008082P00AtanDown_exact q11EdgeS005G008082P00AtanUp_exact q11EdgeS005G008082P00AtanH0_exact q11EdgeS005G008082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P00AtanDown = N3.frac (-7266896743) (1099511627776) := by simp only [q11EdgeS005G008082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G008082P00AtanUp = N3.frac (-3633448371) (549755813888) := by simp only [q11EdgeS005G008082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G008082P00AtanH0 = N3.frac (8947365550737964277123748627414312624018117754585781722580270138064026443128323351803677116928874816516127316416485754276533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8721e75698469edb
  have hBridge7 : q11EdgeS005G008082P00AtanP6 = N3.frac (21686420323879508628743441800213622091221108607487880267862684738654966608856040401156783872053660074480210197069239201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f903ca93f0020b2e
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-7266896743 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G008082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-7266896743 : Int) * (8947365550737964277123748627414312624018117754585781722580270138064026443128323351803677116928874816516127316416485754276533 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-65019581579088113851880918308507788919061043483789890513927494622357634085035087696272984416434070566795768202640290759258035979032019 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G008082P00AtanDown * q11EdgeS005G008082P00AtanH0) = N3.frac (-65019581579088113851880918308507788919061043483789890513927494622357634085035087696272984416434070566795768202640290759258035979032019) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G008082P00AtanDown) = N3.frac (7266896743) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-7266896743) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (7266896743 : Int) * (21686420323879508628743441800213622091221108607487880267862684738654966608856040401156783872053660074480210197069239201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (157592977218929006378656113400582427078927523032602942530505311298567583050669714947042646152181671116469376899037842495234822343 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G008082P00AtanDown) * q11EdgeS005G008082P00AtanP6) = N3.frac (157592977218929006378656113400582427078927523032602942530505311298567583050669714947042646152181671116469376899037842495234822343) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (157592977218929006378656113400582427078927523032602942530505311298567583050669714947042646152181671116469376899037842495234822343 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (157592977218929006378656113400582427078927523032602942530505311298567583050669714947042646152181671116469376899037842495234822343 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G008082P00AtanDown) * q11EdgeS005G008082P00AtanP6) / (13 : Rat)) = N3.frac (157592977218929006378656113400582427078927523032602942530505311298567583050669714947042646152181671116469376899037842495234822343) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-65019581579088113851880918308507788919061043483789890513927494622357634085035087696272984416434070566795768202640290759258035979032019 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (157592977218929006378656113400582427078927523032602942530505311298567583050669714947042646152181671116469376899037842495234822343 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1021850062369491460004200535387180535791915189225431717584577050398205763880463764513924257933640370855729556128379531705857333287996169273786358895654533059967 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G008082P00AtanDown * q11EdgeS005G008082P00AtanH0) - (((-q11EdgeS005G008082P00AtanDown) * q11EdgeS005G008082P00AtanP6) / (13 : Rat))) = N3.frac (-1021850062369491460004200535387180535791915189225431717584577050398205763880463764513924257933640370855729556128379531705857333287996169273786358895654533059967) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-65019581579088113851880918308507788919061043483789890513927494622357634085035087696272984416434070566795768202640290759258035979032019 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (157592977218929006378656113400582427078927523032602942530505311298567583050669714947042646152181671116469376899037842495234822343 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1021850062369491460004200534295061203664737175021344851718540830741238029264525372777522450634567020314588431545373993871238352450863387363454110403677214222977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G008082P00AtanDown * q11EdgeS005G008082P00AtanH0) + (((-q11EdgeS005G008082P00AtanDown) * q11EdgeS005G008082P00AtanP6) / (13 : Rat))) = N3.frac (-1021850062369491460004200534295061203664737175021344851718540830741238029264525372777522450634567020314588431545373993871238352450863387363454110403677214222977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-3633448371 : Int) * 1099511627776 - (-7266896743 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G008082P00AtanUp - q11EdgeS005G008082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1021850062369491460004200534295061203664737175021344851718540830741238029264525372777522450634567020314588431545373993871238352450863387363454110403677214222977 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1021850062228872296555216664232477156448703998778899248382197205250787304018200502802386108276247831902093435704479589758874591122537933298980569592055373245057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G008082P00AtanDown * q11EdgeS005G008082P00AtanH0) + (((-q11EdgeS005G008082P00AtanDown) * q11EdgeS005G008082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G008082P00AtanUp - q11EdgeS005G008082P00AtanDown)) = N3.frac (-1021850062228872296555216664232477156448703998778899248382197205250787304018200502802386108276247831902093435704479589758874591122537933298980569592055373245057) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G008082P00AtanSeries.lo = N3.frac (-1021850062369491460004200535387180535791915189225431717584577050398205763880463764513924257933640370855729556128379531705857333287996169273786358895654533059967) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3870691576be2c1b
  have hBridge53 : q11EdgeS005G008082P00AtanSeries.hi = N3.frac (-1021850062228872296555216664232477156448703998778899248382197205250787304018200502802386108276247831902093435704479589758874591122537933298980569592055373245057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ac2cd9c5d9082f2a
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1021850062369491460004200535387180535791915189225431717584577050398205763880463764513924257933640370855729556128379531705857333287996169273786358895654533059967 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-1021850062369491460004200535387180535791915189225431717584577050398205763880463764513924257933640370855729556128379531705857333287996169273786358895654533059967 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G008082P00AtanDown * q11EdgeS005G008082P00AtanH0) - (((-q11EdgeS005G008082P00AtanDown) * q11EdgeS005G008082P00AtanP6) / (13 : Rat))) = q11EdgeS005G008082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1021850062228872296555216664232477156448703998778899248382197205250787304018200502802386108276247831902093435704479589758874591122537933298980569592055373245057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-1021850062228872296555216664232477156448703998778899248382197205250787304018200502802386108276247831902093435704479589758874591122537933298980569592055373245057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G008082P00AtanDown * q11EdgeS005G008082P00AtanH0) + (((-q11EdgeS005G008082P00AtanDown) * q11EdgeS005G008082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G008082P00AtanUp - q11EdgeS005G008082P00AtanDown)) = q11EdgeS005G008082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d0d10e3cdb4feb48 : q11EdgeS005G008082P00AtanShifted.lo = N3.frac (9390964906841742503164410265568306069915352028299393813679759265506431921601111200577509345381398045844009392804179442527553319758441469663777769964768405536187048925195794609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e2b819c2580afebb : q11EdgeS005G008082P00AtanShifted.hi = N3.frac (9390964906855152991636738096498538598282288812203835947386646577603494610041944298509470838492576086099323883115868585914533271458535012106094480368050835987120381230358857551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P00AtanShifted_exact : atanS q11EdgeS005G008082P00AtanReduced = q11EdgeS005G008082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G008082P00AtanReduced q11EdgeS005G008082P00AtanRatio q11EdgeS005G008082P00AtanIndex q11EdgeS005G008082P00AtanSeries q11EdgeS005G008082P00AtanShifted
    q11EdgeS005G008082P00AtanIndex_exact q11EdgeS005G008082P00AtanRatio_exact q11EdgeS005G008082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G008082P00AtanSeries.lo = N3.frac (-1021850062369491460004200535387180535791915189225431717584577050398205763880463764513924257933640370855729556128379531705857333287996169273786358895654533059967) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3870691576be2c1b
  have hBridge9 : q11EdgeS005G008082P00AtanSeries.hi = N3.frac (-1021850062228872296555216664232477156448703998778899248382197205250787304018200502802386108276247831902093435704479589758874591122537933298980569592055373245057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ac2cd9c5d9082f2a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-1021850062369491460004200535387180535791915189225431717584577050398205763880463764513924257933640370855729556128379531705857333287996169273786358895654533059967 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9390964906841742503164410265568306069915352028299393813679759265506431921601111200577509345381398045844009392804179442527553319758441469663777769964768405536187048925195794609 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G008082P00AtanSeries.lo) = N3.frac (9390964906841742503164410265568306069915352028299393813679759265506431921601111200577509345381398045844009392804179442527553319758441469663777769964768405536187048925195794609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-1021850062228872296555216664232477156448703998778899248382197205250787304018200502802386108276247831902093435704479589758874591122537933298980569592055373245057 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9390964906855152991636738096498538598282288812203835947386646577603494610041944298509470838492576086099323883115868585914533271458535012106094480368050835987120381230358857551 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G008082P00AtanSeries.hi) = N3.frac (9390964906855152991636738096498538598282288812203835947386646577603494610041944298509470838492576086099323883115868585914533271458535012106094480368050835987120381230358857551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G008082P00AtanShifted.lo = N3.frac (9390964906841742503164410265568306069915352028299393813679759265506431921601111200577509345381398045844009392804179442527553319758441469663777769964768405536187048925195794609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0d10e3cdb4feb48
  have hBridge21 : q11EdgeS005G008082P00AtanShifted.hi = N3.frac (9390964906855152991636738096498538598282288812203835947386646577603494610041944298509470838492576086099323883115868585914533271458535012106094480368050835987120381230358857551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2b819c2580afebb
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (9390964906841742503164410265568306069915352028299393813679759265506431921601111200577509345381398045844009392804179442527553319758441469663777769964768405536187048925195794609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9390964906841742503164410265568306069915352028299393813679759265506431921601111200577509345381398045844009392804179442527553319758441469663777769964768405536187048925195794609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G008082P00AtanSeries.lo) = q11EdgeS005G008082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (9390964906855152991636738096498538598282288812203835947386646577603494610041944298509470838492576086099323883115868585914533271458535012106094480368050835987120381230358857551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9390964906855152991636738096498538598282288812203835947386646577603494610041944298509470838492576086099323883115868585914533271458535012106094480368050835987120381230358857551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G008082P00AtanSeries.hi) = q11EdgeS005G008082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G008082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_508616c9c6e06902 : q11EdgeS005G008082P00AtanPositive.lo = N3.frac (9390964906841742503164410265568306069915352028299393813679759265506431921601111200577509345381398045844009392804179442527553319758441469663777769964768405536187048925195794609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_77b6b7cb332b03c9 : q11EdgeS005G008082P00AtanPositive.hi = N3.frac (9390964906855152991636738096498538598282288812203835947386646577603494610041944298509470838492576086099323883115868585914533271458535012106094480368050835987120381230358857551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P00AtanPositive_exact : atanP q11EdgeS005G008082P00AtanMagnitude = q11EdgeS005G008082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G008082P00AtanMagnitude q11EdgeS005G008082P00AtanReduced q11EdgeS005G008082P00AtanShifted q11EdgeS005G008082P00AtanPositive
    q11EdgeS005G008082P00AtanReduced_exact q11EdgeS005G008082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P00AtanMagnitude = N3.frac (2170078768057786429191) (2933632821575000000000) := by simp only [q11EdgeS005G008082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (2170078768057786429191 : Int) * 1 ≤ (1 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G008082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082P00AtanShifted.lo = N3.frac (9390964906841742503164410265568306069915352028299393813679759265506431921601111200577509345381398045844009392804179442527553319758441469663777769964768405536187048925195794609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0d10e3cdb4feb48
  have hBridge10 : q11EdgeS005G008082P00AtanShifted.hi = N3.frac (9390964906855152991636738096498538598282288812203835947386646577603494610041944298509470838492576086099323883115868585914533271458535012106094480368050835987120381230358857551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2b819c2580afebb
  have hBridge11 : q11EdgeS005G008082P00AtanPositive.lo = N3.frac (9390964906841742503164410265568306069915352028299393813679759265506431921601111200577509345381398045844009392804179442527553319758441469663777769964768405536187048925195794609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_508616c9c6e06902
  have hBridge12 : q11EdgeS005G008082P00AtanPositive.hi = N3.frac (9390964906855152991636738096498538598282288812203835947386646577603494610041944298509470838492576086099323883115868585914533271458535012106094480368050835987120381230358857551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77b6b7cb332b03c9
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (9390964906841742503164410265568306069915352028299393813679759265506431921601111200577509345381398045844009392804179442527553319758441469663777769964768405536187048925195794609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9390964906841742503164410265568306069915352028299393813679759265506431921601111200577509345381398045844009392804179442527553319758441469663777769964768405536187048925195794609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G008082P00AtanShifted.lo = q11EdgeS005G008082P00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (9390964906855152991636738096498538598282288812203835947386646577603494610041944298509470838492576086099323883115868585914533271458535012106094480368050835987120381230358857551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9390964906855152991636738096498538598282288812203835947386646577603494610041944298509470838492576086099323883115868585914533271458535012106094480368050835987120381230358857551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G008082P00AtanShifted.hi = q11EdgeS005G008082P00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G008082P00AtanValue_exact : atanI q11EdgeS005G008082P00AtanArgument = q11EdgeS005G008082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G008082P00AtanArgument q11EdgeS005G008082P00AtanMagnitude q11EdgeS005G008082P00AtanPositive q11EdgeS005G008082P00AtanValue
    q11EdgeS005G008082P00AtanMagnitude_exact q11EdgeS005G008082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P00AtanArgument = N3.frac (2170078768057786429191) (2933632821575000000000) := by simp only [q11EdgeS005G008082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 2933632821575000000000 ≤ (2170078768057786429191 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G008082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082P00AtanPositive.lo = N3.frac (9390964906841742503164410265568306069915352028299393813679759265506431921601111200577509345381398045844009392804179442527553319758441469663777769964768405536187048925195794609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_508616c9c6e06902
  have hBridge10 : q11EdgeS005G008082P00AtanPositive.hi = N3.frac (9390964906855152991636738096498538598282288812203835947386646577603494610041944298509470838492576086099323883115868585914533271458535012106094480368050835987120381230358857551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77b6b7cb332b03c9
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (700270160669 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (9390964906841742503164410265568306069915352028299393813679759265506431921601111200577509345381398045844009392804179442527553319758441469663777769964768405536187048925195794609 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 478464858243387306560619863744219806607197501000696191278885056157558676018267949408671605998884200106390351310531564825185184686973398093762354914127788151779390051355459584 rfl
  have hInt13 : (9390964906841742503164410265568306069915352028299393813679759265506431921601111200577509345381398045844009392804179442527553319758441469663777769964768405536187048925195794609 : Int) * 1099511627776 < ((700270160669 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14266523135024783746913793125615700574552666595400289152948600911431476009886588583063018524883151075779778717342062775035833947423967354914955997612216403848220609948644540415 rfl
  have hBridge14 : (rdn q11EdgeS005G008082P00AtanPositive.lo) = N3.frac (700270160669) 1099511627776 := root129_rdn_cert (700270160669 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((700270160671 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (9390964906855152991636738096498538598282288812203835947386646577603494610041944298509470838492576086099323883115868585914533271458535012106094480368050835987120381230358857551 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 478464874455673171093494429299057715110860673858016233094131764463662962821212004159759057183338801625332928183329803411875474793821485123702520955001497457545094519718936575 rfl
  have hInt17 : (9390964906855152991636738096498538598282288812203835947386646577603494610041944298509470838492576086099323883115868585914533271458535012106094480368050835987120381230358857551 : Int) * 1099511627776 ≤ (700270160671 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14266523118812497882380918560060862666049003422542969111133354203125371723083644528311931073698696474260836140469264536449143657317119267885015831571342694542454905480281063424 rfl
  have hBridge18 : (rup q11EdgeS005G008082P00AtanPositive.hi) = N3.frac (700270160671) 1099511627776 := root129_rup_cert (700270160671 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G008082P00AtanValue.lo = N3.frac (700270160669) (1099511627776) := by simp only [q11EdgeS005G008082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G008082P00AtanValue.hi = N3.frac (700270160671) (1099511627776) := by simp only [q11EdgeS005G008082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (700270160669 : Int) * 1099511627776 = (700270160669 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G008082P00AtanPositive.lo) = q11EdgeS005G008082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (700270160671 : Int) * 1099511627776 = (700270160671 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G008082P00AtanPositive.hi) = q11EdgeS005G008082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G008082P00 : EV := ⟨⟨((24940021597 : Rat) / 137438953472), ((49880043195 : Rat) / 274877906944)⟩, ⟨((24280250287 : Rat) / 68719476736), ((388484004593 : Rat) / 1099511627776)⟩, ⟨((700270160669 : Rat) / 1099511627776), ((700270160671 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G008082P00AtU_exact : edge q11EdgeS005G008082P00U q11EdgeS005G008082Y = q11EdgeS005G008082P00 := by
  refine q11Edge082_exact q11EdgeS005G008082P00U q11EdgeS005G008082Y q11EdgeS005G008082P00LogArgument q11EdgeS005G008082P00AtanArgument q11EdgeS005G008082P00LogValue q11EdgeS005G008082P00AtanValue q11EdgeS005G008082P00
    q11EdgeS005G008082P00LogArgument_exact q11EdgeS005G008082P00AtanArgument_exact q11EdgeS005G008082P00LogValue_exact q11EdgeS005G008082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P00U = N3.frac (2170078768057786429191) (2562896631539764045000) := by simp only [q11EdgeS005G008082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 2562896631539764045000 ≤ (2170078768057786429191 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G008082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (512579326307952809 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 512579326307952809 ≤ (586726564315000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G008082P00LogValue.lo = N3.frac (24280250287) (34359738368) := by simp only [q11EdgeS005G008082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G008082P00LogValue.hi = N3.frac (388484004593) (549755813888) := by simp only [q11EdgeS005G008082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (24280250287 : Int) * (68719476736 : Int) = (24280250287 : Int) * 2 * 34359738368 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P00LogValue.lo) = N3.frac (24280250287) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (388484004593 : Int) * (1099511627776 : Int) = (388484004593 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P00LogValue.hi) = N3.frac (388484004593) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G008082P00AtanValue.lo = N3.frac (700270160669) (1099511627776) := by simp only [q11EdgeS005G008082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G008082P00AtanValue.hi = N3.frac (700270160671) (1099511627776) := by simp only [q11EdgeS005G008082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((24280250287 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-44439226449 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P00LogValue.lo) - (1 : Rat)) = N3.frac (-44439226449) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (176120915447869579149306757120000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2170078768057786429191 : Int) * (-44439226449 : Int) * (176120915447869579149306757120000 : Int) = (-96436621785886919044497952872759 : Int) * 2562896631539764045000 * 68719476736 := by decide +kernel
  have hBridge47 : (q11EdgeS005G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P00LogValue.lo) - (1 : Rat))) = N3.frac (-96436621785886919044497952872759) (176120915447869579149306757120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (586726564315000000 : Int) * (700270160669 : Int) * (8806045772393478957465337856 : Int) = (6419798522838053311355234375 : Int) * 512579326307952809 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G008082Y * q11EdgeS005G008082P00AtanValue.lo) = N3.frac (6419798522838053311355234375) (8806045772393478957465337856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (176120915447869579149306757120000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (176120915447869579149306757120000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-96436621785886919044497952872759 : Int) * 8806045772393478957465337856 + (6419798522838053311355234375 : Int) * 176120915447869579149306757120000) * (176120915447869579149306757120000 : Int) = (31959348670874147182606734627241 : Int) * 176120915447869579149306757120000 * 8806045772393478957465337856 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P00AtanValue.lo)) = N3.frac (31959348670874147182606734627241) (176120915447869579149306757120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((388484004593 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-711027623183 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P00LogValue.hi) - (1 : Rat)) = N3.frac (-711027623183) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2817934647165913266388908113920000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (2170078768057786429191 : Int) * (-711027623183 : Int) * (2817934647165913266388908113920000 : Int) = (-1542985948572020625943909459534953 : Int) * 2562896631539764045000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P00LogValue.hi) - (1 : Rat))) = N3.frac (-1542985948572020625943909459534953) (2817934647165913266388908113920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (586726564315000000 : Int) * (700270160671 : Int) * (8806045772393478957465337856 : Int) = (6419798522856388516490078125 : Int) * 512579326307952809 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G008082Y * q11EdgeS005G008082P00AtanValue.hi) = N3.frac (6419798522856388516490078125) (8806045772393478957465337856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2817934647165913266388908113920000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2817934647165913266388908113920000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-1542985948572020625943909459534953 : Int) * 8806045772393478957465337856 + (6419798522856388516490078125 : Int) * 2817934647165913266388908113920000) * (2817934647165913266388908113920000 : Int) = (511349578742023699332915540465047 : Int) * 2817934647165913266388908113920000 * 8806045772393478957465337856 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P00AtanValue.hi)) = N3.frac (511349578742023699332915540465047) (2817934647165913266388908113920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (176120915447869579149306757120000 : Nat) := by decide +kernel
  have hInt79 : (199520172776 : Int) * 176120915447869579149306757120000 ≤ (31959348670874147182606734627241 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (31959348670874147182606734627241 : Int) * 1099511627776 < ((199520172776 : Int)+1) * 176120915447869579149306757120000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P00AtanValue.lo))) = N3.frac (199520172776) 1099511627776 := root129_rdn_cert (199520172776 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2817934647165913266388908113920000 : Nat) := by decide +kernel
  have hInt83 : ((199520172780 : Int)-1) * 2817934647165913266388908113920000 < (511349578742023699332915540465047 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (511349578742023699332915540465047 : Int) * 1099511627776 ≤ (199520172780 : Int) * 2817934647165913266388908113920000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P00AtanValue.hi))) = N3.frac (199520172780) 1099511627776 := root129_rup_cert (199520172780 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G008082P00.g.lo = N3.frac (24940021597) (137438953472) := by simp only [q11EdgeS005G008082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (199520172776 : Int) * 137438953472 = (24940021597 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P00AtanValue.lo))) = q11EdgeS005G008082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G008082P00.g.hi = N3.frac (49880043195) (274877906944) := by simp only [q11EdgeS005G008082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (199520172780 : Int) * 274877906944 = (49880043195 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G008082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P00AtanValue.hi))) = q11EdgeS005G008082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G008082P00.l.lo = N3.frac (24280250287) (68719476736) := by simp only [q11EdgeS005G008082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (24280250287 : Int) * 68719476736 = (24280250287 : Int) * 68719476736 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P00LogValue.lo) = q11EdgeS005G008082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G008082P00.l.hi = N3.frac (388484004593) (1099511627776) := by simp only [q11EdgeS005G008082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (388484004593 : Int) * 1099511627776 = (388484004593 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P00LogValue.hi) = q11EdgeS005G008082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G008082P00.a.lo = N3.frac (700270160669) (1099511627776) := by simp only [q11EdgeS005G008082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (700270160669 : Int) * 1099511627776 = (700270160669 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G008082P00AtanValue.lo = q11EdgeS005G008082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G008082P00.a.hi = N3.frac (700270160671) (1099511627776) := by simp only [q11EdgeS005G008082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (700270160671 : Int) * 1099511627776 = (700270160671 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G008082P00AtanValue.hi = q11EdgeS005G008082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G008082P00_exact : edge (q11EdgeS005G008082X - pinnedEdge 0) q11EdgeS005G008082Y = q11EdgeS005G008082P00 := by
  rw [q11EdgeS005G008082P00U_exact]
  exact q11EdgeS005G008082P00AtU_exact

end Li2Lean.P0.Q11Data
end
