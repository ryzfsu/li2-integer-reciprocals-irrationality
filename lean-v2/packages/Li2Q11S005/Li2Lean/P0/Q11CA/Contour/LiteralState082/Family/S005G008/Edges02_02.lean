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

def q11EdgeS005G008082P02U : Rat := ((1529354610172845417941 : Rat) / 2562896631539764045000)
def q11EdgeS005G008082P02LogArgument : Rat := ((10945127055479031759001390654523198964679481 : Rat) / 6568439143957869066222210014274762025000000)
def q11EdgeS005G008082P02AtanArgument : Rat := ((1529354610172845417941 : Rat) / 2933632821575000000000)
theorem q11EdgeS005G008082P02U_exact : q11EdgeS005G008082X - pinnedEdge 2 = q11EdgeS005G008082P02U := by
  have hBridge1 : q11EdgeS005G008082X = N3.frac (2810802925942727440441) (2562896631539764045000) := by simp only [q11EdgeS005G008082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((2810802925942727440441 : Int) * 32 - (16 : Int) * 2562896631539764045000) * (2562896631539764045000 : Int) = (1529354610172845417941 : Int) * 2562896631539764045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G008082X - pinnedEdge 2) = N3.frac (1529354610172845417941) (2562896631539764045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G008082P02U = N3.frac (1529354610172845417941) (2562896631539764045000) := by simp only [q11EdgeS005G008082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1529354610172845417941 : Int) * 2562896631539764045000 = (1529354610172845417941 : Int) * 2562896631539764045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G008082X - pinnedEdge 2) = q11EdgeS005G008082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G008082P02LogArgument_exact : q11EdgeS005G008082P02U ^ 2 + q11EdgeS005G008082Y ^ 2 = q11EdgeS005G008082P02LogArgument := by
  have hBridge1 : q11EdgeS005G008082P02U = N3.frac (1529354610172845417941) (2562896631539764045000) := by simp only [q11EdgeS005G008082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1529354610172845417941 : Int) * (1529354610172845417941 : Int) * (6568439143957869066222210014274762025000000 : Int) = (2338925523656935973520765654523198964679481 : Int) * 2562896631539764045000 * 2562896631539764045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P02U * q11EdgeS005G008082P02U) = N3.frac (2338925523656935973520765654523198964679481) (6568439143957869066222210014274762025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P02U ^ 2) = (q11EdgeS005G008082P02U * q11EdgeS005G008082P02U) := pow_two q11EdgeS005G008082P02U
  have hBridge8 : (q11EdgeS005G008082P02U ^ 2) = N3.frac (2338925523656935973520765654523198964679481) (6568439143957869066222210014274762025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2338925523656935973520765654523198964679481 : Int) * 262737565758314762648888400570990481 + (344248061272883831419225000000000000 : Int) * 6568439143957869066222210014274762025000000) * (6568439143957869066222210014274762025000000 : Int) = (10945127055479031759001390654523198964679481 : Int) * 6568439143957869066222210014274762025000000 * 262737565758314762648888400570990481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G008082P02U ^ 2) + (q11EdgeS005G008082Y ^ 2)) = N3.frac (10945127055479031759001390654523198964679481) (6568439143957869066222210014274762025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G008082P02LogArgument = N3.frac (10945127055479031759001390654523198964679481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10945127055479031759001390654523198964679481 : Int) * 6568439143957869066222210014274762025000000 = (10945127055479031759001390654523198964679481 : Int) * 6568439143957869066222210014274762025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G008082P02U ^ 2) + (q11EdgeS005G008082Y ^ 2)) = q11EdgeS005G008082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G008082P02AtanArgument_exact : q11EdgeS005G008082P02U / q11EdgeS005G008082Y = q11EdgeS005G008082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G008082P02U = N3.frac (1529354610172845417941) (2562896631539764045000) := by simp only [q11EdgeS005G008082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082Y = N3.frac (586726564315000000) (512579326307952809) := by simp only [q11EdgeS005G008082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (586726564315000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1529354610172845417941 : Int) * 512579326307952809 * (2933632821575000000000 : Int) = (1529354610172845417941 : Int) * 2562896631539764045000 * (586726564315000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P02U / q11EdgeS005G008082Y) = N3.frac (1529354610172845417941) (2933632821575000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G008082P02AtanArgument = N3.frac (1529354610172845417941) (2933632821575000000000) := by simp only [q11EdgeS005G008082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1529354610172845417941 : Int) * 2933632821575000000000 = (1529354610172845417941 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G008082P02U / q11EdgeS005G008082Y) = q11EdgeS005G008082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G008082P02LogK : Int := 1
def q11EdgeS005G008082P02LogDown : Rat := ((458034785785 : Rat) / 549755813888)
def q11EdgeS005G008082P02LogUp : Rat := ((916069571571 : Rat) / 1099511627776)
def q11EdgeS005G008082P02LogY : Rat := ((-91721028103 : Rat) / 1007790599673)
theorem q11EdgeS005G008082P02LogK_exact : logRed q11EdgeS005G008082P02LogArgument = q11EdgeS005G008082P02LogK := by
  have hBridge1 : q11EdgeS005G008082P02LogArgument = N3.frac (10945127055479031759001390654523198964679481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (6568439143957869066222210014274762025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-1702304205351195604612199487367626403641079 : Int) * 10945127055479031759001390654523198964679481 + (2836584979520457674869822211399472572505864 : Int) * 6568439143957869066222210014274762025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G008082P02LogArgument.num = (10945127055479031759001390654523198964679481 : Int) ∧ q11EdgeS005G008082P02LogArgument.den = (6568439143957869066222210014274762025000000 : Nat) := N3.canonical hInt2 (-1702304205351195604612199487367626403641079) (2836584979520457674869822211399472572505864) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 10945127055479031759001390654523198964679481 := by decide +kernel
  have hInt6 : (10945127055479031759001390654523198964679481 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 10945127055479031759001390654523198964679481 = 142 := N3.log2 hInt5 hInt6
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
  have hInt21 : (10945127055479031759001390654523198964679481 : Int) * 1 * (6568439143957869066222210014274762025000000 : Int) = (10945127055479031759001390654523198964679481 : Int) * 6568439143957869066222210014274762025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082P02LogArgument / pow2z (0 : Int)) = N3.frac (10945127055479031759001390654523198964679481) (6568439143957869066222210014274762025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (4 : Int) * 6568439143957869066222210014274762025000000 < (10945127055479031759001390654523198964679481 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G008082P02LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 142 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G008082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G008082P02LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 10945127055479031759001390654523198964679481 : Int) - (Nat.log2 6568439143957869066222210014274762025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G008082P02LogArgument (0) he hBridge42
theorem q11EdgeS005G008082P02LogDown_exact : rdn (q11EdgeS005G008082P02LogArgument / pow2z q11EdgeS005G008082P02LogK) = q11EdgeS005G008082P02LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G008082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G008082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G008082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P02LogArgument = N3.frac (10945127055479031759001390654523198964679481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (13136878287915738132444420028549524050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10945127055479031759001390654523198964679481 : Int) * 1 * (13136878287915738132444420028549524050000000 : Int) = (10945127055479031759001390654523198964679481 : Int) * 6568439143957869066222210014274762025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P02LogArgument / pow2z q11EdgeS005G008082P02LogK) = N3.frac (10945127055479031759001390654523198964679481) (13136878287915738132444420028549524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13136878287915738132444420028549524050000000 : Nat) := by decide +kernel
  have hInt17 : (916069571570 : Int) * 13136878287915738132444420028549524050000000 ≤ (10945127055479031759001390654523198964679481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (10945127055479031759001390654523198964679481 : Int) * 1099511627776 < ((916069571570 : Int)+1) * 13136878287915738132444420028549524050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G008082P02LogArgument / pow2z q11EdgeS005G008082P02LogK)) = N3.frac (916069571570) 1099511627776 := root129_rdn_cert (916069571570 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G008082P02LogDown = N3.frac (458034785785) (549755813888) := by simp only [q11EdgeS005G008082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (916069571570 : Int) * 549755813888 = (458034785785 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G008082P02LogArgument / pow2z q11EdgeS005G008082P02LogK)) = q11EdgeS005G008082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G008082P02LogUp_exact : rup (q11EdgeS005G008082P02LogArgument / pow2z q11EdgeS005G008082P02LogK) = q11EdgeS005G008082P02LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G008082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G008082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G008082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P02LogArgument = N3.frac (10945127055479031759001390654523198964679481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (13136878287915738132444420028549524050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10945127055479031759001390654523198964679481 : Int) * 1 * (13136878287915738132444420028549524050000000 : Int) = (10945127055479031759001390654523198964679481 : Int) * 6568439143957869066222210014274762025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P02LogArgument / pow2z q11EdgeS005G008082P02LogK) = N3.frac (10945127055479031759001390654523198964679481) (13136878287915738132444420028549524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13136878287915738132444420028549524050000000 : Nat) := by decide +kernel
  have hInt17 : ((916069571571 : Int)-1) * 13136878287915738132444420028549524050000000 < (10945127055479031759001390654523198964679481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (10945127055479031759001390654523198964679481 : Int) * 1099511627776 ≤ (916069571571 : Int) * 13136878287915738132444420028549524050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G008082P02LogArgument / pow2z q11EdgeS005G008082P02LogK)) = N3.frac (916069571571) 1099511627776 := root129_rup_cert (916069571571 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G008082P02LogUp = N3.frac (916069571571) (1099511627776) := by simp only [q11EdgeS005G008082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (916069571571 : Int) * 1099511627776 = (916069571571 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G008082P02LogArgument / pow2z q11EdgeS005G008082P02LogK)) = q11EdgeS005G008082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G008082P02LogY_exact : logCoordinate q11EdgeS005G008082P02LogDown = q11EdgeS005G008082P02LogY := by
  have hBridge1 : q11EdgeS005G008082P02LogDown = N3.frac (458034785785) (549755813888) := by simp only [q11EdgeS005G008082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((458034785785 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-91721028103 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G008082P02LogDown - (1 : Rat)) = N3.frac (-91721028103) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((458034785785 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1007790599673 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G008082P02LogDown + (1 : Rat)) = N3.frac (1007790599673) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1007790599673 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1007790599673 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-91721028103 : Int) * 549755813888 * (1007790599673 : Int) = (-91721028103 : Int) * 549755813888 * (1007790599673 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G008082P02LogDown - (1 : Rat)) / (q11EdgeS005G008082P02LogDown + (1 : Rat))) = N3.frac (-91721028103) (1007790599673) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G008082P02LogDown = ((q11EdgeS005G008082P02LogDown - (1 : Rat)) / (q11EdgeS005G008082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G008082P02LogDown = N3.frac (-91721028103) (1007790599673) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G008082P02LogY = N3.frac (-91721028103) (1007790599673) := by simp only [q11EdgeS005G008082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1007790599673 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1007790599673 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-91721028103 : Int) * 1007790599673 = (-91721028103 : Int) * 1007790599673 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G008082P02LogDown = q11EdgeS005G008082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G008082P02LogH0 : Rat := ((417221999343846400545806161096669302309453550924745273234829072525927153446565674119347541384588229474386311231734459487308 : Rat) / 416067468405083898785903759954148021417412543494076432813614459281539475624995912138169567310761042539905455155148745674865)
def q11EdgeS005G008082P02LogH1 : Rat := ((137235903953157168470758604552938731381033502128288967116533794863395539748517398004675150691310027 : Rat) / 409659616602102429731999280862907451099013214212095905796125456515435637224031151320049128054917185)
def q11EdgeS005G008082P02LogH2 : Rat := ((81150475513599746238033824853652758320708003058334430067539673550941911648 : Rat) / 403350452074255377670110852819412007360780861310269268081659611754207189265)
def q11EdgeS005G008082P02LogH3 : Rat := ((11420409979322716265453815104845568225913335067351 : Rat) / 79427690987919178071831665525998117408016145050157)
def q11EdgeS005G008082P02LogH4 : Rat := ((1249752838183150696309300 : Rat) / 11172060820681914424776219)
def q11EdgeS005G008082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G008082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G008082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G008082P02LogP1 : Rat := ((8412746996271315778609 : Rat) / 1015641892789264947706929)
def q11EdgeS005G008082P02LogP2 : Rat := ((70774312023272046018994143868850207901974881 : Rat) / 1031528454388560754179632019818157368935274611041)
def q11EdgeS005G008082P02LogP3 : Rat := ((595406380886950774809177108067729279448103100338723315187275120529 : Rat) / 1047663511881182799143145072258213006131898341065634462549765225335603089)
def q11EdgeS005G008082P02LogP4 : Rat := ((5009003242367470092194887054603964570692248800232969786793417515548939944859419954964161 : Rat) / 1064050952213253064238959171072486885971462894057391963106819367572560096685795198233893839103681)
def q11EdgeS005G008082P02LogP5 : Rat := ((42139476981540215560990314799736167706770335080280138579361437974804356610767669873611315792539569056405432049 : Rat) / 1080694723130088048794555220660124730954318294789808916398998595536466170454534836722518356651327383220533649753633105649)
def q11EdgeS005G008082P02LogP6 : Rat := ((354508758400896700921336342321550571454682779557680350135036677241273542447112360121439023310258145557295204120286838039151477239841 : Rat) / 1097598834127213252142713441474524625071607576866625874457162948835247141174629348283859519982790889863862033231814657372412676582189483346341921)
theorem q11EdgeS005G008082P02LogH6_exact : hsum (q11EdgeS005G008082P02LogY ^ 2) 6 0 = q11EdgeS005G008082P02LogH6 := by
  have hBridge1 : q11EdgeS005G008082P02LogY = N3.frac (-91721028103) (1007790599673) := by simp only [q11EdgeS005G008082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1007790599673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1007790599673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1015641892789264947706929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-91721028103 : Int) * (-91721028103 : Int) * (1015641892789264947706929 : Int) = (8412746996271315778609 : Int) * 1007790599673 * 1007790599673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogY) = N3.frac (8412746996271315778609) (1015641892789264947706929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P02LogY ^ 2) = (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogY) := pow_two q11EdgeS005G008082P02LogY
  have hBridge8 : (q11EdgeS005G008082P02LogY ^ 2) = N3.frac (8412746996271315778609) (1015641892789264947706929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G008082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G008082P02LogH5_exact : hsum (q11EdgeS005G008082P02LogY ^ 2) 5 1 = q11EdgeS005G008082P02LogH5 := by
  have hBridge1 : q11EdgeS005G008082P02LogY = N3.frac (-91721028103) (1007790599673) := by simp only [q11EdgeS005G008082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1007790599673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1007790599673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1015641892789264947706929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-91721028103 : Int) * (-91721028103 : Int) * (1015641892789264947706929 : Int) = (8412746996271315778609 : Int) * 1007790599673 * 1007790599673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogY) = N3.frac (8412746996271315778609) (1015641892789264947706929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P02LogY ^ 2) = (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogY) := pow_two q11EdgeS005G008082P02LogY
  have hBridge8 : (q11EdgeS005G008082P02LogY ^ 2) = N3.frac (8412746996271315778609) (1015641892789264947706929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1015641892789264947706929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8412746996271315778609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1015641892789264947706929 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P02LogY ^ 2) * q11EdgeS005G008082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G008082P02LogY ^ 2) * q11EdgeS005G008082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G008082P02LogY ^ 2) * q11EdgeS005G008082P02LogH6)) = q11EdgeS005G008082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P02LogY ^ 2) 5 0 q11EdgeS005G008082P02LogH6 q11EdgeS005G008082P02LogH5 q11EdgeS005G008082P02LogH6_exact hBridge32
theorem q11EdgeS005G008082P02LogH4_exact : hsum (q11EdgeS005G008082P02LogY ^ 2) 4 2 = q11EdgeS005G008082P02LogH4 := by
  have hBridge1 : q11EdgeS005G008082P02LogY = N3.frac (-91721028103) (1007790599673) := by simp only [q11EdgeS005G008082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1007790599673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1007790599673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1015641892789264947706929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-91721028103 : Int) * (-91721028103 : Int) * (1015641892789264947706929 : Int) = (8412746996271315778609 : Int) * 1007790599673 * 1007790599673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogY) = N3.frac (8412746996271315778609) (1015641892789264947706929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P02LogY ^ 2) = (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogY) := pow_two q11EdgeS005G008082P02LogY
  have hBridge8 : (q11EdgeS005G008082P02LogY ^ 2) = N3.frac (8412746996271315778609) (1015641892789264947706929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P02LogH4 = N3.frac (1249752838183150696309300) (11172060820681914424776219) := by simp only [q11EdgeS005G008082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1015641892789264947706929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11172060820681914424776219 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8412746996271315778609 : Int) * (1 : Int) * (11172060820681914424776219 : Int) = (8412746996271315778609 : Int) * 1015641892789264947706929 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P02LogY ^ 2) * q11EdgeS005G008082P02LogH5) = N3.frac (8412746996271315778609) (11172060820681914424776219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11172060820681914424776219 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11172060820681914424776219 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11172060820681914424776219 + (8412746996271315778609 : Int) * 9) * (11172060820681914424776219 : Int) = (1249752838183150696309300 : Int) * 9 * 11172060820681914424776219 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G008082P02LogY ^ 2) * q11EdgeS005G008082P02LogH5)) = N3.frac (1249752838183150696309300) (11172060820681914424776219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11172060820681914424776219 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11172060820681914424776219 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1249752838183150696309300 : Int) * 11172060820681914424776219 = (1249752838183150696309300 : Int) * 11172060820681914424776219 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G008082P02LogY ^ 2) * q11EdgeS005G008082P02LogH5)) = q11EdgeS005G008082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P02LogY ^ 2) 4 1 q11EdgeS005G008082P02LogH5 q11EdgeS005G008082P02LogH4 q11EdgeS005G008082P02LogH5_exact hBridge32
theorem q11EdgeS005G008082P02LogH3_exact : hsum (q11EdgeS005G008082P02LogY ^ 2) 3 3 = q11EdgeS005G008082P02LogH3 := by
  have hBridge1 : q11EdgeS005G008082P02LogY = N3.frac (-91721028103) (1007790599673) := by simp only [q11EdgeS005G008082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1007790599673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1007790599673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1015641892789264947706929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-91721028103 : Int) * (-91721028103 : Int) * (1015641892789264947706929 : Int) = (8412746996271315778609 : Int) * 1007790599673 * 1007790599673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogY) = N3.frac (8412746996271315778609) (1015641892789264947706929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P02LogY ^ 2) = (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogY) := pow_two q11EdgeS005G008082P02LogY
  have hBridge8 : (q11EdgeS005G008082P02LogY ^ 2) = N3.frac (8412746996271315778609) (1015641892789264947706929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P02LogH3 = N3.frac (11420409979322716265453815104845568225913335067351) (79427690987919178071831665525998117408016145050157) := by simp only [q11EdgeS005G008082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P02LogH4 = N3.frac (1249752838183150696309300) (11172060820681914424776219) := by simp only [q11EdgeS005G008082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1015641892789264947706929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11172060820681914424776219 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11346812998274168295975952217999731058288020721451 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8412746996271315778609 : Int) * (1249752838183150696309300 : Int) * (11346812998274168295975952217999731058288020721451 : Int) = (10513854435506852782551840977976738232187763700 : Int) * 1015641892789264947706929 * 11172060820681914424776219 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P02LogY ^ 2) * q11EdgeS005G008082P02LogH4) = N3.frac (10513854435506852782551840977976738232187763700) (11346812998274168295975952217999731058288020721451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11346812998274168295975952217999731058288020721451 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (79427690987919178071831665525998117408016145050157 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11346812998274168295975952217999731058288020721451 + (10513854435506852782551840977976738232187763700 : Int) * 7) * (79427690987919178071831665525998117408016145050157 : Int) = (11420409979322716265453815104845568225913335067351 : Int) * 7 * 11346812998274168295975952217999731058288020721451 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G008082P02LogY ^ 2) * q11EdgeS005G008082P02LogH4)) = N3.frac (11420409979322716265453815104845568225913335067351) (79427690987919178071831665525998117408016145050157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (79427690987919178071831665525998117408016145050157 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (79427690987919178071831665525998117408016145050157 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11420409979322716265453815104845568225913335067351 : Int) * 79427690987919178071831665525998117408016145050157 = (11420409979322716265453815104845568225913335067351 : Int) * 79427690987919178071831665525998117408016145050157 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G008082P02LogY ^ 2) * q11EdgeS005G008082P02LogH4)) = q11EdgeS005G008082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P02LogY ^ 2) 3 2 q11EdgeS005G008082P02LogH4 q11EdgeS005G008082P02LogH3 q11EdgeS005G008082P02LogH4_exact hBridge32
theorem q11EdgeS005G008082P02LogH2_exact : hsum (q11EdgeS005G008082P02LogY ^ 2) 2 4 = q11EdgeS005G008082P02LogH2 := by
  have hBridge1 : q11EdgeS005G008082P02LogY = N3.frac (-91721028103) (1007790599673) := by simp only [q11EdgeS005G008082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1007790599673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1007790599673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1015641892789264947706929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-91721028103 : Int) * (-91721028103 : Int) * (1015641892789264947706929 : Int) = (8412746996271315778609 : Int) * 1007790599673 * 1007790599673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogY) = N3.frac (8412746996271315778609) (1015641892789264947706929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P02LogY ^ 2) = (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogY) := pow_two q11EdgeS005G008082P02LogY
  have hBridge8 : (q11EdgeS005G008082P02LogY ^ 2) = N3.frac (8412746996271315778609) (1015641892789264947706929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P02LogH2 = N3.frac (81150475513599746238033824853652758320708003058334430067539673550941911648) (403350452074255377670110852819412007360780861310269268081659611754207189265) := by simp only [q11EdgeS005G008082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P02LogH3 = N3.frac (11420409979322716265453815104845568225913335067351) (79427690987919178071831665525998117408016145050157) := by simp only [q11EdgeS005G008082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1015641892789264947706929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (79427690987919178071831665525998117408016145050157 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (80670090414851075534022170563882401472156172262053853616331922350841437853 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8412746996271315778609 : Int) * (11420409979322716265453815104845568225913335067351 : Int) * (80670090414851075534022170563882401472156172262053853616331922350841437853 : Int) = (96077019749734140802330857954071369710366159256115290241550240020094759 : Int) * 1015641892789264947706929 * 79427690987919178071831665525998117408016145050157 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P02LogY ^ 2) * q11EdgeS005G008082P02LogH3) = N3.frac (96077019749734140802330857954071369710366159256115290241550240020094759) (80670090414851075534022170563882401472156172262053853616331922350841437853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (80670090414851075534022170563882401472156172262053853616331922350841437853 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (403350452074255377670110852819412007360780861310269268081659611754207189265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 80670090414851075534022170563882401472156172262053853616331922350841437853 + (96077019749734140802330857954071369710366159256115290241550240020094759 : Int) * 5) * (403350452074255377670110852819412007360780861310269268081659611754207189265 : Int) = (81150475513599746238033824853652758320708003058334430067539673550941911648 : Int) * 5 * 80670090414851075534022170563882401472156172262053853616331922350841437853 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G008082P02LogY ^ 2) * q11EdgeS005G008082P02LogH3)) = N3.frac (81150475513599746238033824853652758320708003058334430067539673550941911648) (403350452074255377670110852819412007360780861310269268081659611754207189265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (403350452074255377670110852819412007360780861310269268081659611754207189265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (403350452074255377670110852819412007360780861310269268081659611754207189265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (81150475513599746238033824853652758320708003058334430067539673550941911648 : Int) * 403350452074255377670110852819412007360780861310269268081659611754207189265 = (81150475513599746238033824853652758320708003058334430067539673550941911648 : Int) * 403350452074255377670110852819412007360780861310269268081659611754207189265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G008082P02LogY ^ 2) * q11EdgeS005G008082P02LogH3)) = q11EdgeS005G008082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P02LogY ^ 2) 2 3 q11EdgeS005G008082P02LogH3 q11EdgeS005G008082P02LogH2 q11EdgeS005G008082P02LogH3_exact hBridge32
theorem q11EdgeS005G008082P02LogH1_exact : hsum (q11EdgeS005G008082P02LogY ^ 2) 1 5 = q11EdgeS005G008082P02LogH1 := by
  have hBridge1 : q11EdgeS005G008082P02LogY = N3.frac (-91721028103) (1007790599673) := by simp only [q11EdgeS005G008082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1007790599673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1007790599673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1015641892789264947706929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-91721028103 : Int) * (-91721028103 : Int) * (1015641892789264947706929 : Int) = (8412746996271315778609 : Int) * 1007790599673 * 1007790599673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogY) = N3.frac (8412746996271315778609) (1015641892789264947706929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P02LogY ^ 2) = (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogY) := pow_two q11EdgeS005G008082P02LogY
  have hBridge8 : (q11EdgeS005G008082P02LogY ^ 2) = N3.frac (8412746996271315778609) (1015641892789264947706929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P02LogH1 = N3.frac (137235903953157168470758604552938731381033502128288967116533794863395539748517398004675150691310027) (409659616602102429731999280862907451099013214212095905796125456515435637224031151320049128054917185) := by simp only [q11EdgeS005G008082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P02LogH2 = N3.frac (81150475513599746238033824853652758320708003058334430067539673550941911648) (403350452074255377670110852819412007360780861310269268081659611754207189265) := by simp only [q11EdgeS005G008082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1015641892789264947706929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (403350452074255377670110852819412007360780861310269268081659611754207189265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (409659616602102429731999280862907451099013214212095905796125456515435637224031151320049128054917185 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8412746996271315778609 : Int) * (81150475513599746238033824853652758320708003058334430067539673550941911648 : Int) * (409659616602102429731999280862907451099013214212095905796125456515435637224031151320049128054917185 : Int) = (682698419123025226758844265302914348029097390923665184491976024916994007173680897992108006337632 : Int) * 1015641892789264947706929 * 403350452074255377670110852819412007360780861310269268081659611754207189265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P02LogY ^ 2) * q11EdgeS005G008082P02LogH2) = N3.frac (682698419123025226758844265302914348029097390923665184491976024916994007173680897992108006337632) (409659616602102429731999280862907451099013214212095905796125456515435637224031151320049128054917185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (409659616602102429731999280862907451099013214212095905796125456515435637224031151320049128054917185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (409659616602102429731999280862907451099013214212095905796125456515435637224031151320049128054917185 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 409659616602102429731999280862907451099013214212095905796125456515435637224031151320049128054917185 + (682698419123025226758844265302914348029097390923665184491976024916994007173680897992108006337632 : Int) * 3) * (409659616602102429731999280862907451099013214212095905796125456515435637224031151320049128054917185 : Int) = (137235903953157168470758604552938731381033502128288967116533794863395539748517398004675150691310027 : Int) * 3 * 409659616602102429731999280862907451099013214212095905796125456515435637224031151320049128054917185 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G008082P02LogY ^ 2) * q11EdgeS005G008082P02LogH2)) = N3.frac (137235903953157168470758604552938731381033502128288967116533794863395539748517398004675150691310027) (409659616602102429731999280862907451099013214212095905796125456515435637224031151320049128054917185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (409659616602102429731999280862907451099013214212095905796125456515435637224031151320049128054917185 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (409659616602102429731999280862907451099013214212095905796125456515435637224031151320049128054917185 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (137235903953157168470758604552938731381033502128288967116533794863395539748517398004675150691310027 : Int) * 409659616602102429731999280862907451099013214212095905796125456515435637224031151320049128054917185 = (137235903953157168470758604552938731381033502128288967116533794863395539748517398004675150691310027 : Int) * 409659616602102429731999280862907451099013214212095905796125456515435637224031151320049128054917185 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G008082P02LogY ^ 2) * q11EdgeS005G008082P02LogH2)) = q11EdgeS005G008082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P02LogY ^ 2) 1 4 q11EdgeS005G008082P02LogH2 q11EdgeS005G008082P02LogH1 q11EdgeS005G008082P02LogH2_exact hBridge32
theorem q11EdgeS005G008082P02LogH0_exact : hsum (q11EdgeS005G008082P02LogY ^ 2) 0 6 = q11EdgeS005G008082P02LogH0 := by
  have hBridge1 : q11EdgeS005G008082P02LogY = N3.frac (-91721028103) (1007790599673) := by simp only [q11EdgeS005G008082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1007790599673 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1007790599673 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1015641892789264947706929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-91721028103 : Int) * (-91721028103 : Int) * (1015641892789264947706929 : Int) = (8412746996271315778609 : Int) * 1007790599673 * 1007790599673 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogY) = N3.frac (8412746996271315778609) (1015641892789264947706929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P02LogY ^ 2) = (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogY) := pow_two q11EdgeS005G008082P02LogY
  have hBridge8 : (q11EdgeS005G008082P02LogY ^ 2) = N3.frac (8412746996271315778609) (1015641892789264947706929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P02LogH0 = N3.frac (417221999343846400545806161096669302309453550924745273234829072525927153446565674119347541384588229474386311231734459487308) (416067468405083898785903759954148021417412543494076432813614459281539475624995912138169567310761042539905455155148745674865) := by simp only [q11EdgeS005G008082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P02LogH1 = N3.frac (137235903953157168470758604552938731381033502128288967116533794863395539748517398004675150691310027) (409659616602102429731999280862907451099013214212095905796125456515435637224031151320049128054917185) := by simp only [q11EdgeS005G008082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1015641892789264947706929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (409659616602102429731999280862907451099013214212095905796125456515435637224031151320049128054917185 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (416067468405083898785903759954148021417412543494076432813614459281539475624995912138169567310761042539905455155148745674865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8412746996271315778609 : Int) * (137235903953157168470758604552938731381033502128288967116533794863395539748517398004675150691310027 : Int) * (416067468405083898785903759954148021417412543494076432813614459281539475624995912138169567310761042539905455155148745674865 : Int) = (1154530938762501759902401142521280892041007430668840421214613244387677821569761981177974073827186934480856076585713812443 : Int) * 1015641892789264947706929 * 409659616602102429731999280862907451099013214212095905796125456515435637224031151320049128054917185 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P02LogY ^ 2) * q11EdgeS005G008082P02LogH1) = N3.frac (1154530938762501759902401142521280892041007430668840421214613244387677821569761981177974073827186934480856076585713812443) (416067468405083898785903759954148021417412543494076432813614459281539475624995912138169567310761042539905455155148745674865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (416067468405083898785903759954148021417412543494076432813614459281539475624995912138169567310761042539905455155148745674865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (416067468405083898785903759954148021417412543494076432813614459281539475624995912138169567310761042539905455155148745674865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 416067468405083898785903759954148021417412543494076432813614459281539475624995912138169567310761042539905455155148745674865 + (1154530938762501759902401142521280892041007430668840421214613244387677821569761981177974073827186934480856076585713812443 : Int) * 1) * (416067468405083898785903759954148021417412543494076432813614459281539475624995912138169567310761042539905455155148745674865 : Int) = (417221999343846400545806161096669302309453550924745273234829072525927153446565674119347541384588229474386311231734459487308 : Int) * 1 * 416067468405083898785903759954148021417412543494076432813614459281539475624995912138169567310761042539905455155148745674865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G008082P02LogY ^ 2) * q11EdgeS005G008082P02LogH1)) = N3.frac (417221999343846400545806161096669302309453550924745273234829072525927153446565674119347541384588229474386311231734459487308) (416067468405083898785903759954148021417412543494076432813614459281539475624995912138169567310761042539905455155148745674865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (416067468405083898785903759954148021417412543494076432813614459281539475624995912138169567310761042539905455155148745674865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (416067468405083898785903759954148021417412543494076432813614459281539475624995912138169567310761042539905455155148745674865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (417221999343846400545806161096669302309453550924745273234829072525927153446565674119347541384588229474386311231734459487308 : Int) * 416067468405083898785903759954148021417412543494076432813614459281539475624995912138169567310761042539905455155148745674865 = (417221999343846400545806161096669302309453550924745273234829072525927153446565674119347541384588229474386311231734459487308 : Int) * 416067468405083898785903759954148021417412543494076432813614459281539475624995912138169567310761042539905455155148745674865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G008082P02LogY ^ 2) * q11EdgeS005G008082P02LogH1)) = q11EdgeS005G008082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P02LogY ^ 2) 0 5 q11EdgeS005G008082P02LogH1 q11EdgeS005G008082P02LogH0 q11EdgeS005G008082P02LogH1_exact hBridge32
theorem q11EdgeS005G008082P02LogP0_exact : (q11EdgeS005G008082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G008082P02LogP0 := by
  have hBridge1 : q11EdgeS005G008082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G008082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G008082P02LogP1_exact : (q11EdgeS005G008082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G008082P02LogP1 := by
  have hBridge1 : q11EdgeS005G008082P02LogP1 = N3.frac (8412746996271315778609) (1015641892789264947706929) := by simp only [q11EdgeS005G008082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P02LogY = N3.frac (-91721028103) (1007790599673) := by simp only [q11EdgeS005G008082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1007790599673 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1007790599673 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1015641892789264947706929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-91721028103 : Int) * (-91721028103 : Int) * (1015641892789264947706929 : Int) = (8412746996271315778609 : Int) * 1007790599673 * 1007790599673 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogY) = N3.frac (8412746996271315778609) (1015641892789264947706929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P02LogY ^ 2) = (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogY) := pow_two q11EdgeS005G008082P02LogY
  have hBridge10 : (q11EdgeS005G008082P02LogY ^ 2) = N3.frac (8412746996271315778609) (1015641892789264947706929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1015641892789264947706929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1015641892789264947706929 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (8412746996271315778609 : Int) * (1015641892789264947706929 : Int) = (8412746996271315778609 : Int) * 1 * 1015641892789264947706929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P02LogP0 * (q11EdgeS005G008082P02LogY ^ 2)) = N3.frac (8412746996271315778609) (1015641892789264947706929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1015641892789264947706929 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1015641892789264947706929 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8412746996271315778609 : Int) * 1015641892789264947706929 = (8412746996271315778609 : Int) * 1015641892789264947706929 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P02LogP0 * (q11EdgeS005G008082P02LogY ^ 2)) = q11EdgeS005G008082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P02LogY ^ 2) 0 q11EdgeS005G008082P02LogP0 q11EdgeS005G008082P02LogP1 q11EdgeS005G008082P02LogP0_exact hBridge19
theorem q11EdgeS005G008082P02LogP2_exact : (q11EdgeS005G008082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G008082P02LogP2 := by
  have hBridge1 : q11EdgeS005G008082P02LogP2 = N3.frac (70774312023272046018994143868850207901974881) (1031528454388560754179632019818157368935274611041) := by simp only [q11EdgeS005G008082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P02LogP1 = N3.frac (8412746996271315778609) (1015641892789264947706929) := by simp only [q11EdgeS005G008082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P02LogY = N3.frac (-91721028103) (1007790599673) := by simp only [q11EdgeS005G008082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1007790599673 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1007790599673 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1015641892789264947706929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-91721028103 : Int) * (-91721028103 : Int) * (1015641892789264947706929 : Int) = (8412746996271315778609 : Int) * 1007790599673 * 1007790599673 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogY) = N3.frac (8412746996271315778609) (1015641892789264947706929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P02LogY ^ 2) = (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogY) := pow_two q11EdgeS005G008082P02LogY
  have hBridge10 : (q11EdgeS005G008082P02LogY ^ 2) = N3.frac (8412746996271315778609) (1015641892789264947706929) := hBridge9.trans hBridge8
  have hInt11 : (1015641892789264947706929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1015641892789264947706929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1031528454388560754179632019818157368935274611041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8412746996271315778609 : Int) * (8412746996271315778609 : Int) * (1031528454388560754179632019818157368935274611041 : Int) = (70774312023272046018994143868850207901974881 : Int) * 1015641892789264947706929 * 1015641892789264947706929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P02LogP1 * (q11EdgeS005G008082P02LogY ^ 2)) = N3.frac (70774312023272046018994143868850207901974881) (1031528454388560754179632019818157368935274611041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1031528454388560754179632019818157368935274611041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1031528454388560754179632019818157368935274611041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (70774312023272046018994143868850207901974881 : Int) * 1031528454388560754179632019818157368935274611041 = (70774312023272046018994143868850207901974881 : Int) * 1031528454388560754179632019818157368935274611041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P02LogP1 * (q11EdgeS005G008082P02LogY ^ 2)) = q11EdgeS005G008082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P02LogY ^ 2) 1 q11EdgeS005G008082P02LogP1 q11EdgeS005G008082P02LogP2 q11EdgeS005G008082P02LogP1_exact hBridge19
theorem q11EdgeS005G008082P02LogP3_exact : (q11EdgeS005G008082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G008082P02LogP3 := by
  have hBridge1 : q11EdgeS005G008082P02LogP3 = N3.frac (595406380886950774809177108067729279448103100338723315187275120529) (1047663511881182799143145072258213006131898341065634462549765225335603089) := by simp only [q11EdgeS005G008082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P02LogP2 = N3.frac (70774312023272046018994143868850207901974881) (1031528454388560754179632019818157368935274611041) := by simp only [q11EdgeS005G008082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P02LogY = N3.frac (-91721028103) (1007790599673) := by simp only [q11EdgeS005G008082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1007790599673 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1007790599673 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1015641892789264947706929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-91721028103 : Int) * (-91721028103 : Int) * (1015641892789264947706929 : Int) = (8412746996271315778609 : Int) * 1007790599673 * 1007790599673 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogY) = N3.frac (8412746996271315778609) (1015641892789264947706929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P02LogY ^ 2) = (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogY) := pow_two q11EdgeS005G008082P02LogY
  have hBridge10 : (q11EdgeS005G008082P02LogY ^ 2) = N3.frac (8412746996271315778609) (1015641892789264947706929) := hBridge9.trans hBridge8
  have hInt11 : (1031528454388560754179632019818157368935274611041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1015641892789264947706929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1047663511881182799143145072258213006131898341065634462549765225335603089 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (70774312023272046018994143868850207901974881 : Int) * (8412746996271315778609 : Int) * (1047663511881182799143145072258213006131898341065634462549765225335603089 : Int) = (595406380886950774809177108067729279448103100338723315187275120529 : Int) * 1031528454388560754179632019818157368935274611041 * 1015641892789264947706929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P02LogP2 * (q11EdgeS005G008082P02LogY ^ 2)) = N3.frac (595406380886950774809177108067729279448103100338723315187275120529) (1047663511881182799143145072258213006131898341065634462549765225335603089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1047663511881182799143145072258213006131898341065634462549765225335603089 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1047663511881182799143145072258213006131898341065634462549765225335603089 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (595406380886950774809177108067729279448103100338723315187275120529 : Int) * 1047663511881182799143145072258213006131898341065634462549765225335603089 = (595406380886950774809177108067729279448103100338723315187275120529 : Int) * 1047663511881182799143145072258213006131898341065634462549765225335603089 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P02LogP2 * (q11EdgeS005G008082P02LogY ^ 2)) = q11EdgeS005G008082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P02LogY ^ 2) 2 q11EdgeS005G008082P02LogP2 q11EdgeS005G008082P02LogP3 q11EdgeS005G008082P02LogP2_exact hBridge19
theorem q11EdgeS005G008082P02LogP4_exact : (q11EdgeS005G008082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G008082P02LogP4 := by
  have hBridge1 : q11EdgeS005G008082P02LogP4 = N3.frac (5009003242367470092194887054603964570692248800232969786793417515548939944859419954964161) (1064050952213253064238959171072486885971462894057391963106819367572560096685795198233893839103681) := by simp only [q11EdgeS005G008082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P02LogP3 = N3.frac (595406380886950774809177108067729279448103100338723315187275120529) (1047663511881182799143145072258213006131898341065634462549765225335603089) := by simp only [q11EdgeS005G008082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P02LogY = N3.frac (-91721028103) (1007790599673) := by simp only [q11EdgeS005G008082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1007790599673 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1007790599673 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1015641892789264947706929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-91721028103 : Int) * (-91721028103 : Int) * (1015641892789264947706929 : Int) = (8412746996271315778609 : Int) * 1007790599673 * 1007790599673 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogY) = N3.frac (8412746996271315778609) (1015641892789264947706929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P02LogY ^ 2) = (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogY) := pow_two q11EdgeS005G008082P02LogY
  have hBridge10 : (q11EdgeS005G008082P02LogY ^ 2) = N3.frac (8412746996271315778609) (1015641892789264947706929) := hBridge9.trans hBridge8
  have hInt11 : (1047663511881182799143145072258213006131898341065634462549765225335603089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1015641892789264947706929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1064050952213253064238959171072486885971462894057391963106819367572560096685795198233893839103681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (595406380886950774809177108067729279448103100338723315187275120529 : Int) * (8412746996271315778609 : Int) * (1064050952213253064238959171072486885971462894057391963106819367572560096685795198233893839103681 : Int) = (5009003242367470092194887054603964570692248800232969786793417515548939944859419954964161 : Int) * 1047663511881182799143145072258213006131898341065634462549765225335603089 * 1015641892789264947706929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P02LogP3 * (q11EdgeS005G008082P02LogY ^ 2)) = N3.frac (5009003242367470092194887054603964570692248800232969786793417515548939944859419954964161) (1064050952213253064238959171072486885971462894057391963106819367572560096685795198233893839103681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1064050952213253064238959171072486885971462894057391963106819367572560096685795198233893839103681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1064050952213253064238959171072486885971462894057391963106819367572560096685795198233893839103681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5009003242367470092194887054603964570692248800232969786793417515548939944859419954964161 : Int) * 1064050952213253064238959171072486885971462894057391963106819367572560096685795198233893839103681 = (5009003242367470092194887054603964570692248800232969786793417515548939944859419954964161 : Int) * 1064050952213253064238959171072486885971462894057391963106819367572560096685795198233893839103681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P02LogP3 * (q11EdgeS005G008082P02LogY ^ 2)) = q11EdgeS005G008082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P02LogY ^ 2) 3 q11EdgeS005G008082P02LogP3 q11EdgeS005G008082P02LogP4 q11EdgeS005G008082P02LogP3_exact hBridge19
theorem q11EdgeS005G008082P02LogP5_exact : (q11EdgeS005G008082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G008082P02LogP5 := by
  have hBridge1 : q11EdgeS005G008082P02LogP5 = N3.frac (42139476981540215560990314799736167706770335080280138579361437974804356610767669873611315792539569056405432049) (1080694723130088048794555220660124730954318294789808916398998595536466170454534836722518356651327383220533649753633105649) := by simp only [q11EdgeS005G008082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P02LogP4 = N3.frac (5009003242367470092194887054603964570692248800232969786793417515548939944859419954964161) (1064050952213253064238959171072486885971462894057391963106819367572560096685795198233893839103681) := by simp only [q11EdgeS005G008082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P02LogY = N3.frac (-91721028103) (1007790599673) := by simp only [q11EdgeS005G008082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1007790599673 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1007790599673 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1015641892789264947706929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-91721028103 : Int) * (-91721028103 : Int) * (1015641892789264947706929 : Int) = (8412746996271315778609 : Int) * 1007790599673 * 1007790599673 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogY) = N3.frac (8412746996271315778609) (1015641892789264947706929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P02LogY ^ 2) = (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogY) := pow_two q11EdgeS005G008082P02LogY
  have hBridge10 : (q11EdgeS005G008082P02LogY ^ 2) = N3.frac (8412746996271315778609) (1015641892789264947706929) := hBridge9.trans hBridge8
  have hInt11 : (1064050952213253064238959171072486885971462894057391963106819367572560096685795198233893839103681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1015641892789264947706929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1080694723130088048794555220660124730954318294789808916398998595536466170454534836722518356651327383220533649753633105649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5009003242367470092194887054603964570692248800232969786793417515548939944859419954964161 : Int) * (8412746996271315778609 : Int) * (1080694723130088048794555220660124730954318294789808916398998595536466170454534836722518356651327383220533649753633105649 : Int) = (42139476981540215560990314799736167706770335080280138579361437974804356610767669873611315792539569056405432049 : Int) * 1064050952213253064238959171072486885971462894057391963106819367572560096685795198233893839103681 * 1015641892789264947706929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P02LogP4 * (q11EdgeS005G008082P02LogY ^ 2)) = N3.frac (42139476981540215560990314799736167706770335080280138579361437974804356610767669873611315792539569056405432049) (1080694723130088048794555220660124730954318294789808916398998595536466170454534836722518356651327383220533649753633105649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1080694723130088048794555220660124730954318294789808916398998595536466170454534836722518356651327383220533649753633105649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1080694723130088048794555220660124730954318294789808916398998595536466170454534836722518356651327383220533649753633105649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (42139476981540215560990314799736167706770335080280138579361437974804356610767669873611315792539569056405432049 : Int) * 1080694723130088048794555220660124730954318294789808916398998595536466170454534836722518356651327383220533649753633105649 = (42139476981540215560990314799736167706770335080280138579361437974804356610767669873611315792539569056405432049 : Int) * 1080694723130088048794555220660124730954318294789808916398998595536466170454534836722518356651327383220533649753633105649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P02LogP4 * (q11EdgeS005G008082P02LogY ^ 2)) = q11EdgeS005G008082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P02LogY ^ 2) 4 q11EdgeS005G008082P02LogP4 q11EdgeS005G008082P02LogP5 q11EdgeS005G008082P02LogP4_exact hBridge19
theorem q11EdgeS005G008082P02LogP6_exact : (q11EdgeS005G008082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G008082P02LogP6 := by
  have hBridge1 : q11EdgeS005G008082P02LogP6 = N3.frac (354508758400896700921336342321550571454682779557680350135036677241273542447112360121439023310258145557295204120286838039151477239841) (1097598834127213252142713441474524625071607576866625874457162948835247141174629348283859519982790889863862033231814657372412676582189483346341921) := by simp only [q11EdgeS005G008082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P02LogP5 = N3.frac (42139476981540215560990314799736167706770335080280138579361437974804356610767669873611315792539569056405432049) (1080694723130088048794555220660124730954318294789808916398998595536466170454534836722518356651327383220533649753633105649) := by simp only [q11EdgeS005G008082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P02LogY = N3.frac (-91721028103) (1007790599673) := by simp only [q11EdgeS005G008082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1007790599673 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1007790599673 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1015641892789264947706929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-91721028103 : Int) * (-91721028103 : Int) * (1015641892789264947706929 : Int) = (8412746996271315778609 : Int) * 1007790599673 * 1007790599673 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogY) = N3.frac (8412746996271315778609) (1015641892789264947706929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P02LogY ^ 2) = (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogY) := pow_two q11EdgeS005G008082P02LogY
  have hBridge10 : (q11EdgeS005G008082P02LogY ^ 2) = N3.frac (8412746996271315778609) (1015641892789264947706929) := hBridge9.trans hBridge8
  have hInt11 : (1080694723130088048794555220660124730954318294789808916398998595536466170454534836722518356651327383220533649753633105649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1015641892789264947706929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1097598834127213252142713441474524625071607576866625874457162948835247141174629348283859519982790889863862033231814657372412676582189483346341921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (42139476981540215560990314799736167706770335080280138579361437974804356610767669873611315792539569056405432049 : Int) * (8412746996271315778609 : Int) * (1097598834127213252142713441474524625071607576866625874457162948835247141174629348283859519982790889863862033231814657372412676582189483346341921 : Int) = (354508758400896700921336342321550571454682779557680350135036677241273542447112360121439023310258145557295204120286838039151477239841 : Int) * 1080694723130088048794555220660124730954318294789808916398998595536466170454534836722518356651327383220533649753633105649 * 1015641892789264947706929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P02LogP5 * (q11EdgeS005G008082P02LogY ^ 2)) = N3.frac (354508758400896700921336342321550571454682779557680350135036677241273542447112360121439023310258145557295204120286838039151477239841) (1097598834127213252142713441474524625071607576866625874457162948835247141174629348283859519982790889863862033231814657372412676582189483346341921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1097598834127213252142713441474524625071607576866625874457162948835247141174629348283859519982790889863862033231814657372412676582189483346341921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1097598834127213252142713441474524625071607576866625874457162948835247141174629348283859519982790889863862033231814657372412676582189483346341921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (354508758400896700921336342321550571454682779557680350135036677241273542447112360121439023310258145557295204120286838039151477239841 : Int) * 1097598834127213252142713441474524625071607576866625874457162948835247141174629348283859519982790889863862033231814657372412676582189483346341921 = (354508758400896700921336342321550571454682779557680350135036677241273542447112360121439023310258145557295204120286838039151477239841 : Int) * 1097598834127213252142713441474524625071607576866625874457162948835247141174629348283859519982790889863862033231814657372412676582189483346341921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P02LogP5 * (q11EdgeS005G008082P02LogY ^ 2)) = q11EdgeS005G008082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P02LogY ^ 2) 5 q11EdgeS005G008082P02LogP5 q11EdgeS005G008082P02LogP6 q11EdgeS005G008082P02LogP5_exact hBridge19
def q11EdgeS005G008082P02LogPositive : QI := ⟨((140357636883 : Rat) / 274877906944), ((280715273767 : Rat) / 549755813888)⟩
theorem q11EdgeS005G008082P02LogPositive_exact : logPos q11EdgeS005G008082P02LogArgument q11EdgeS005G008082P02LogK = q11EdgeS005G008082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G008082P02LogArgument q11EdgeS005G008082P02LogK q11EdgeS005G008082P02LogDown q11EdgeS005G008082P02LogUp q11EdgeS005G008082P02LogY q11EdgeS005G008082P02LogH0 q11EdgeS005G008082P02LogP6 q11EdgeS005G008082P02LogPositive
    q11EdgeS005G008082P02LogDown_exact q11EdgeS005G008082P02LogUp_exact q11EdgeS005G008082P02LogY_exact q11EdgeS005G008082P02LogH0_exact q11EdgeS005G008082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P02LogDown = N3.frac (458034785785) (549755813888) := by simp only [q11EdgeS005G008082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G008082P02LogUp = N3.frac (916069571571) (1099511627776) := by simp only [q11EdgeS005G008082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G008082P02LogY = N3.frac (-91721028103) (1007790599673) := by simp only [q11EdgeS005G008082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G008082P02LogH0 = N3.frac (417221999343846400545806161096669302309453550924745273234829072525927153446565674119347541384588229474386311231734459487308) (416067468405083898785903759954148021417412543494076432813614459281539475624995912138169567310761042539905455155148745674865) := by simp only [q11EdgeS005G008082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G008082P02LogP6 = N3.frac (354508758400896700921336342321550571454682779557680350135036677241273542447112360121439023310258145557295204120286838039151477239841) (1097598834127213252142713441474524625071607576866625874457162948835247141174629348283859519982790889863862033231814657372412676582189483346341921) := by simp only [q11EdgeS005G008082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (458034785785 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G008082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1007790599673 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-91721028103 : Int) * 1 < (0 : Int) * 1007790599673 := by decide +kernel
  have hBridge16 : q11EdgeS005G008082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G008082P02LogY) = N3.frac (91721028103) (1007790599673) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-91721028103) (1007790599673))
  have hInt18 : (1007790599673 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (416067468405083898785903759954148021417412543494076432813614459281539475624995912138169567310761042539905455155148745674865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (419308883488386483239322786883456277488060634651927482948529210557966308878736596761899527872670809007297981683531363657185963433319145 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-91721028103 : Int) * (417221999343846400545806161096669302309453550924745273234829072525927153446565674119347541384588229474386311231734459487308 : Int) * (419308883488386483239322786883456277488060634651927482948529210557966308878736596761899527872670809007297981683531363657185963433319145 : Int) = (-38268030727006783264577281440738150376822791946941702844488171079551989637403243504735815619359772526703199771164420904068892039816724 : Int) * 1007790599673 * 416067468405083898785903759954148021417412543494076432813614459281539475624995912138169567310761042539905455155148745674865 := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogH0) = N3.frac (-38268030727006783264577281440738150376822791946941702844488171079551989637403243504735815619359772526703199771164420904068892039816724) (419308883488386483239322786883456277488060634651927482948529210557966308878736596761899527872670809007297981683531363657185963433319145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (419308883488386483239322786883456277488060634651927482948529210557966308878736596761899527872670809007297981683531363657185963433319145 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (419308883488386483239322786883456277488060634651927482948529210557966308878736596761899527872670809007297981683531363657185963433319145 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-38268030727006783264577281440738150376822791946941702844488171079551989637403243504735815619359772526703199771164420904068892039816724 : Int) * (419308883488386483239322786883456277488060634651927482948529210557966308878736596761899527872670809007297981683531363657185963433319145 : Int) = (-76536061454013566529154562881476300753645583893883405688976342159103979274806487009471631238719545053406399542328841808137784079633448 : Int) * 1 * 419308883488386483239322786883456277488060634651927482948529210557966308878736596761899527872670809007297981683531363657185963433319145 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogH0)) = N3.frac (-76536061454013566529154562881476300753645583893883405688976342159103979274806487009471631238719545053406399542328841808137784079633448) (419308883488386483239322786883456277488060634651927482948529210557966308878736596761899527872670809007297981683531363657185963433319145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1007790599673 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1097598834127213252142713441474524625071607576866625874457162948835247141174629348283859519982790889863862033231814657372412676582189483346341921 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1106149787245449900945257731361008761253520890456547332359322261556950733283538600520495959070346757536062815802427547775334801819591743492923971315488791833 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (91721028103 : Int) * (354508758400896700921336342321550571454682779557680350135036677241273542447112360121439023310258145557295204120286838039151477239841 : Int) * (1106149787245449900945257731361008761253520890456547332359322261556950733283538600520495959070346757536062815802427547775334801819591743492923971315488791833 : Int) = (32515907792048283645605876646390168226930668814760153304226578918182591098301956173897165149841059456845338013783950464210022058189421232251623 : Int) * 1007790599673 * 1097598834127213252142713441474524625071607576866625874457162948835247141174629348283859519982790889863862033231814657372412676582189483346341921 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G008082P02LogY) * q11EdgeS005G008082P02LogP6) = N3.frac (32515907792048283645605876646390168226930668814760153304226578918182591098301956173897165149841059456845338013783950464210022058189421232251623) (1106149787245449900945257731361008761253520890456547332359322261556950733283538600520495959070346757536062815802427547775334801819591743492923971315488791833) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1007790599673 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1007790599673 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1015641892789264947706929 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-91721028103 : Int) * (-91721028103 : Int) * (1015641892789264947706929 : Int) = (8412746996271315778609 : Int) * 1007790599673 * 1007790599673 := by decide +kernel
  have hBridge37 : (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogY) = N3.frac (8412746996271315778609) (1015641892789264947706929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G008082P02LogY ^ 2) = (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogY) := pow_two q11EdgeS005G008082P02LogY
  have hBridge39 : (q11EdgeS005G008082P02LogY ^ 2) = N3.frac (8412746996271315778609) (1015641892789264947706929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1015641892789264947706929 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1015641892789264947706929 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1015641892789264947706929 - (8412746996271315778609 : Int) * 1) * (1015641892789264947706929 : Int) = (1007229145792993631928320 : Int) * 1 * 1015641892789264947706929 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G008082P02LogY ^ 2)) = N3.frac (1007229145792993631928320) (1015641892789264947706929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1106149787245449900945257731361008761253520890456547332359322261556950733283538600520495959070346757536062815802427547775334801819591743492923971315488791833 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1015641892789264947706929 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1096987346855640024311595551706106597121198331385114765170810389532331075302440641650093471304426478944988428749328450412886707481279165781664607142296944640 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1007229145792993631928320 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (32515907792048283645605876646390168226930668814760153304226578918182591098301956173897165149841059456845338013783950464210022058189421232251623 : Int) * 1015641892789264947706929 * (1096987346855640024311595551706106597121198331385114765170810389532331075302440641650093471304426478944988428749328450412886707481279165781664607142296944640 : Int) = (32515907792048283645605876646390168226930668814760153304226578918182591098301956173897165149841059456845338013783950464210022058189421232251623 : Int) * 1106149787245449900945257731361008761253520890456547332359322261556950733283538600520495959070346757536062815802427547775334801819591743492923971315488791833 * (1007229145792993631928320 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G008082P02LogY) * q11EdgeS005G008082P02LogP6) / ((1 : Rat) - (q11EdgeS005G008082P02LogY ^ 2))) = N3.frac (32515907792048283645605876646390168226930668814760153304226578918182591098301956173897165149841059456845338013783950464210022058189421232251623) (1096987346855640024311595551706106597121198331385114765170810389532331075302440641650093471304426478944988428749328450412886707481279165781664607142296944640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1096987346855640024311595551706106597121198331385114765170810389532331075302440641650093471304426478944988428749328450412886707481279165781664607142296944640 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (548493673427820012155797775853053298560599165692557382585405194766165537651220320825046735652213239472494214374664225206443353740639582890832303571148472320 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (32515907792048283645605876646390168226930668814760153304226578918182591098301956173897165149841059456845338013783950464210022058189421232251623 : Int) * (548493673427820012155797775853053298560599165692557382585405194766165537651220320825046735652213239472494214374664225206443353740639582890832303571148472320 : Int) = (32515907792048283645605876646390168226930668814760153304226578918182591098301956173897165149841059456845338013783950464210022058189421232251623 : Int) * 1 * 1096987346855640024311595551706106597121198331385114765170810389532331075302440641650093471304426478944988428749328450412886707481279165781664607142296944640 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G008082P02LogY) * q11EdgeS005G008082P02LogP6) / ((1 : Rat) - (q11EdgeS005G008082P02LogY ^ 2)))) = N3.frac (32515907792048283645605876646390168226930668814760153304226578918182591098301956173897165149841059456845338013783950464210022058189421232251623) (548493673427820012155797775853053298560599165692557382585405194766165537651220320825046735652213239472494214374664225206443353740639582890832303571148472320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G008082P02LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G008082P02LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G008082P02LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G008082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((916069571571 : Int) * 549755813888 - (458034785785 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G008082P02LogUp - q11EdgeS005G008082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (916069571570 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (458034785785 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (916069571570 : Int) = (1 : Int) * 1099511627776 * (458034785785 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G008082P02LogUp - q11EdgeS005G008082P02LogDown) / q11EdgeS005G008082P02LogDown) = N3.frac (1) (916069571570) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (419308883488386483239322786883456277488060634651927482948529210557966308878736596761899527872670809007297981683531363657185963433319145 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (548493673427820012155797775853053298560599165692557382585405194766165537651220320825046735652213239472494214374664225206443353740639582890832303571148472320 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (42234012853942140935996428740685103989166135758326918459076199996994746399143964703528598645220419439382054506849145340896138238029247882594087374978432368640 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-76536061454013566529154562881476300753645583893883405688976342159103979274806487009471631238719545053406399542328841808137784079633448 : Int) * 548493673427820012155797775853053298560599165692557382585405194766165537651220320825046735652213239472494214374664225206443353740639582890832303571148472320 - (32515907792048283645605876646390168226930668814760153304226578918182591098301956173897165149841059456845338013783950464210022058189421232251623 : Int) * 419308883488386483239322786883456277488060634651927482948529210557966308878736596761899527872670809007297981683531363657185963433319145) * (42234012853942140935996428740685103989166135758326918459076199996994746399143964703528598645220419439382054506849145340896138238029247882594087374978432368640 : Int) = (-7708935180071118802846815933656944553081949571721021763153313136450325888786482073096635953696827734421482929842699930920780322717574863235975464972384419707 : Int) * 419308883488386483239322786883456277488060634651927482948529210557966308878736596761899527872670809007297981683531363657185963433319145 * 548493673427820012155797775853053298560599165692557382585405194766165537651220320825046735652213239472494214374664225206443353740639582890832303571148472320 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G008082P02LogY) * q11EdgeS005G008082P02LogP6) / ((1 : Rat) - (q11EdgeS005G008082P02LogY ^ 2))))) = N3.frac (-7708935180071118802846815933656944553081949571721021763153313136450325888786482073096635953696827734421482929842699930920780322717574863235975464972384419707) (42234012853942140935996428740685103989166135758326918459076199996994746399143964703528598645220419439382054506849145340896138238029247882594087374978432368640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G008082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (42234012853942140935996428740685103989166135758326918459076199996994746399143964703528598645220419439382054506849145340896138238029247882594087374978432368640 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (4027749333757604688262598871296415709416020942528430791766757964801287307657619924881801476022760337770657969174303564157117675593304432162674653528064000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-7708935180071118802846815933656944553081949571721021763153313136450325888786482073096635953696827734421482929842699930920780322717574863235975464972384419707 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 42234012853942140935996428740685103989166135758326918459076199996994746399143964703528598645220419439382054506849145340896138238029247882594087374978432368640) * (4027749333757604688262598871296415709416020942528430791766757964801287307657619924881801476022760337770657969174303564157117675593304432162674653528064000000000000000000000 : Int) = (2056641745888840242912660262359793551390192050021829241548528155077947875203429147507272925036904746867153536351907924046165523864046014200094193037267387507778935581181813 : Int) * 42234012853942140935996428740685103989166135758326918459076199996994746399143964703528598645220419439382054506849145340896138238029247882594087374978432368640 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G008082P02LogY) * q11EdgeS005G008082P02LogP6) / ((1 : Rat) - (q11EdgeS005G008082P02LogY ^ 2))))) + ((q11EdgeS005G008082P02LogK : Rat) * L2.lo)) = N3.frac (2056641745888840242912660262359793551390192050021829241548528155077947875203429147507272925036904746867153536351907924046165523864046014200094193037267387507778935581181813) (4027749333757604688262598871296415709416020942528430791766757964801287307657619924881801476022760337770657969174303564157117675593304432162674653528064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (419308883488386483239322786883456277488060634651927482948529210557966308878736596761899527872670809007297981683531363657185963433319145 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (548493673427820012155797775853053298560599165692557382585405194766165537651220320825046735652213239472494214374664225206443353740639582890832303571148472320 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (2815600856929476062399761916045673599277742383888461230605079999799649759942930980235239909681361295958803633789943022726409215868616525506272491665228824576 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-76536061454013566529154562881476300753645583893883405688976342159103979274806487009471631238719545053406399542328841808137784079633448 : Int) * 548493673427820012155797775853053298560599165692557382585405194766165537651220320825046735652213239472494214374664225206443353740639582890832303571148472320 + (32515907792048283645605876646390168226930668814760153304226578918182591098301956173897165149841059456845338013783950464210022058189421232251623 : Int) * 419308883488386483239322786883456277488060634651927482948529210557966308878736596761899527872670809007297981683531363657185963433319145) * (2815600856929476062399761916045673599277742383888461230605079999799649759942930980235239909681361295958803633789943022726409215868616525506272491665228824576 : Int) = (-513929012004407423536456033198368083205227032387604962677056004856098333042205463604499830163069838065893827112423049924443839623072434655934286273507844651 : Int) * 419308883488386483239322786883456277488060634651927482948529210557966308878736596761899527872670809007297981683531363657185963433319145 * 548493673427820012155797775853053298560599165692557382585405194766165537651220320825046735652213239472494214374664225206443353740639582890832303571148472320 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082P02LogY) * q11EdgeS005G008082P02LogP6) / ((1 : Rat) - (q11EdgeS005G008082P02LogY ^ 2))))) = N3.frac (-513929012004407423536456033198368083205227032387604962677056004856098333042205463604499830163069838065893827112423049924443839623072434655934286273507844651) (2815600856929476062399761916045673599277742383888461230605079999799649759942930980235239909681361295958803633789943022726409215868616525506272491665228824576) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2815600856929476062399761916045673599277742383888461230605079999799649759942930980235239909681361295958803633789943022726409215868616525506272491665228824576 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (916069571570 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (14078004284647380311998809580228367996388711919442306153025399998998248799714654901176199548406806479794018168949715113632046079343082627531362458326144122880 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-513929012004407423536456033198368083205227032387604962677056004856098333042205463604499830163069838065893827112423049924443839623072434655934286273507844651 : Int) * 916069571570 + (1 : Int) * 2815600856929476062399761916045673599277742383888461230605079999799649759942930980235239909681361295958803633789943022726409215868616525506272491665228824576) * (14078004284647380311998809580228367996388711919442306153025399998998248799714654901176199548406806479794018168949715113632046079343082627531362458326144122880 : Int) = (-2569645060006669284581438400945898284733531236815830710291562410348736737333504858639851614918681900976500930106241482738741231363806788376534513142424070871 : Int) * 2815600856929476062399761916045673599277742383888461230605079999799649759942930980235239909681361295958803633789943022726409215868616525506272491665228824576 * 916069571570 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082P02LogY) * q11EdgeS005G008082P02LogP6) / ((1 : Rat) - (q11EdgeS005G008082P02LogY ^ 2))))) + ((q11EdgeS005G008082P02LogUp - q11EdgeS005G008082P02LogDown) / q11EdgeS005G008082P02LogDown)) = N3.frac (-2569645060006669284581438400945898284733531236815830710291562410348736737333504858639851614918681900976500930106241482738741231363806788376534513142424070871) (14078004284647380311998809580228367996388711919442306153025399998998248799714654901176199548406806479794018168949715113632046079343082627531362458326144122880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G008082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14078004284647380311998809580228367996388711919442306153025399998998248799714654901176199548406806479794018168949715113632046079343082627531362458326144122880 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (1342583111252534896087532957098805236472006980842810263922252654933762435885873308293933825340920112590219323058101188052372558531101477387558217842688000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-2569645060006669284581438400945898284733531236815830710291562410348736737333504858639851614918681900976500930106241482738741231363806788376534513142424070871 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 14078004284647380311998809580228367996388711919442306153025399998998248799714654901176199548406806479794018168949715113632046079343082627531362458326144122880) * (1342583111252534896087532957098805236472006980842810263922252654933762435885873308293933825340920112590219323058101188052372558531101477387558217842688000000000000000000000 : Int) = (685547248631238187620436071278731685296458323175147721739695441835803518522203855989454205887314488560525023253967855319667157702308107290460197110671944179857957806101209 : Int) * 14078004284647380311998809580228367996388711919442306153025399998998248799714654901176199548406806479794018168949715113632046079343082627531362458326144122880 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082P02LogY) * q11EdgeS005G008082P02LogP6) / ((1 : Rat) - (q11EdgeS005G008082P02LogY ^ 2))))) + ((q11EdgeS005G008082P02LogUp - q11EdgeS005G008082P02LogDown) / q11EdgeS005G008082P02LogDown)) + ((q11EdgeS005G008082P02LogK : Rat) * L2.hi)) = N3.frac (685547248631238187620436071278731685296458323175147721739695441835803518522203855989454205887314488560525023253967855319667157702308107290460197110671944179857957806101209) (1342583111252534896087532957098805236472006980842810263922252654933762435885873308293933825340920112590219323058101188052372558531101477387558217842688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4027749333757604688262598871296415709416020942528430791766757964801287307657619924881801476022760337770657969174303564157117675593304432162674653528064000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (561430547532 : Int) * 4027749333757604688262598871296415709416020942528430791766757964801287307657619924881801476022760337770657969174303564157117675593304432162674653528064000000000000000000000 ≤ (2056641745888840242912660262359793551390192050021829241548528155077947875203429147507272925036904746867153536351907924046165523864046014200094193037267387507778935581181813 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (2056641745888840242912660262359793551390192050021829241548528155077947875203429147507272925036904746867153536351907924046165523864046014200094193037267387507778935581181813 : Int) * 1099511627776 < ((561430547532 : Int)+1) * 4027749333757604688262598871296415709416020942528430791766757964801287307657619924881801476022760337770657969174303564157117675593304432162674653528064000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G008082P02LogY) * q11EdgeS005G008082P02LogP6) / ((1 : Rat) - (q11EdgeS005G008082P02LogY ^ 2))))) + ((q11EdgeS005G008082P02LogK : Rat) * L2.lo))) = N3.frac (561430547532) 1099511627776 := root129_rdn_cert (561430547532 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1342583111252534896087532957098805236472006980842810263922252654933762435885873308293933825340920112590219323058101188052372558531101477387558217842688000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((561430547534 : Int)-1) * 1342583111252534896087532957098805236472006980842810263922252654933762435885873308293933825340920112590219323058101188052372558531101477387558217842688000000000000000000000 < (685547248631238187620436071278731685296458323175147721739695441835803518522203855989454205887314488560525023253967855319667157702308107290460197110671944179857957806101209 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (685547248631238187620436071278731685296458323175147721739695441835803518522203855989454205887314488560525023253967855319667157702308107290460197110671944179857957806101209 : Int) * 1099511627776 ≤ (561430547534 : Int) * 1342583111252534896087532957098805236472006980842810263922252654933762435885873308293933825340920112590219323058101188052372558531101477387558217842688000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082P02LogY) * q11EdgeS005G008082P02LogP6) / ((1 : Rat) - (q11EdgeS005G008082P02LogY ^ 2))))) + ((q11EdgeS005G008082P02LogUp - q11EdgeS005G008082P02LogDown) / q11EdgeS005G008082P02LogDown)) + ((q11EdgeS005G008082P02LogK : Rat) * L2.hi))) = N3.frac (561430547534) 1099511627776 := root129_rup_cert (561430547534 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G008082P02LogPositive.lo = N3.frac (140357636883) (274877906944) := by simp only [q11EdgeS005G008082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G008082P02LogPositive.hi = N3.frac (280715273767) (549755813888) := by simp only [q11EdgeS005G008082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (561430547532 : Int) * 274877906944 = (140357636883 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G008082P02LogY) * q11EdgeS005G008082P02LogP6) / ((1 : Rat) - (q11EdgeS005G008082P02LogY ^ 2))))) + ((q11EdgeS005G008082P02LogK : Rat) * L2.lo))) = q11EdgeS005G008082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (561430547534 : Int) * 549755813888 = (280715273767 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G008082P02LogY * q11EdgeS005G008082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082P02LogY) * q11EdgeS005G008082P02LogP6) / ((1 : Rat) - (q11EdgeS005G008082P02LogY ^ 2))))) + ((q11EdgeS005G008082P02LogUp - q11EdgeS005G008082P02LogDown) / q11EdgeS005G008082P02LogDown)) + ((q11EdgeS005G008082P02LogK : Rat) * L2.hi))) = q11EdgeS005G008082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G008082P02LogValue : QI := ⟨((140357636883 : Rat) / 274877906944), ((280715273767 : Rat) / 549755813888)⟩
theorem q11EdgeS005G008082P02LogValue_exact : logI q11EdgeS005G008082P02LogArgument = q11EdgeS005G008082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G008082P02LogArgument q11EdgeS005G008082P02LogK q11EdgeS005G008082P02LogPositive q11EdgeS005G008082P02LogValue q11EdgeS005G008082P02LogK_exact q11EdgeS005G008082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P02LogArgument = N3.frac (10945127055479031759001390654523198964679481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (6568439143957869066222210014274762025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 6568439143957869066222210014274762025000000 < (10945127055479031759001390654523198964679481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G008082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082P02LogPositive.lo = N3.frac (140357636883) (274877906944) := by simp only [q11EdgeS005G008082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G008082P02LogPositive.hi = N3.frac (280715273767) (549755813888) := by simp only [q11EdgeS005G008082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G008082P02LogValue.lo = N3.frac (140357636883) (274877906944) := by simp only [q11EdgeS005G008082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G008082P02LogValue.hi = N3.frac (280715273767) (549755813888) := by simp only [q11EdgeS005G008082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (140357636883 : Int) * 274877906944 = (140357636883 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G008082P02LogPositive.lo = q11EdgeS005G008082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (280715273767 : Int) * 549755813888 = (280715273767 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G008082P02LogPositive.hi = q11EdgeS005G008082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G008082P02AtanMagnitude : Rat := ((1529354610172845417941 : Rat) / 2933632821575000000000)
def q11EdgeS005G008082P02AtanReduced : Rat := ((1529354610172845417941 : Rat) / 2933632821575000000000)
def q11EdgeS005G008082P02AtanRatio : Rat := ((125076398770690835882 : Rat) / 7396620253322845417941)
def q11EdgeS005G008082P02AtanDown : Rat := ((18592674775 : Rat) / 1099511627776)
def q11EdgeS005G008082P02AtanUp : Rat := ((2324084347 : Rat) / 137438953472)
def q11EdgeS005G008082P02AtanIndex : Nat := 2
theorem q11EdgeS005G008082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G008082P02AtanArgument = q11EdgeS005G008082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G008082P02AtanArgument = N3.frac (1529354610172845417941) (2933632821575000000000) := by simp only [q11EdgeS005G008082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 2933632821575000000000 ≤ (1529354610172845417941 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G008082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G008082P02AtanMagnitude = N3.frac (1529354610172845417941) (2933632821575000000000) := by simp only [q11EdgeS005G008082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1529354610172845417941 : Int) * 2933632821575000000000 = (1529354610172845417941 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G008082P02AtanArgument = q11EdgeS005G008082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G008082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G008082P02AtanMagnitude = q11EdgeS005G008082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G008082P02AtanMagnitude = N3.frac (1529354610172845417941) (2933632821575000000000) := by simp only [q11EdgeS005G008082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (1529354610172845417941 : Int) * 1 ≤ (1 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G008082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G008082P02AtanReduced = N3.frac (1529354610172845417941) (2933632821575000000000) := by simp only [q11EdgeS005G008082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1529354610172845417941 : Int) * 2933632821575000000000 = (1529354610172845417941 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G008082P02AtanMagnitude = q11EdgeS005G008082P02AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G008082P02AtanIndex_exact : atIdx q11EdgeS005G008082P02AtanReduced = q11EdgeS005G008082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G008082P02AtanReduced = N3.frac (1529354610172845417941) (2933632821575000000000) := by simp only [q11EdgeS005G008082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 2933632821575000000000 ≤ (1529354610172845417941 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G008082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (3 : Int) * 2933632821575000000000 ≤ (1529354610172845417941 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G008082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (1529354610172845417941 : Int) * 8 < (5 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G008082P02AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G008082P02AtanIndex]
theorem q11EdgeS005G008082P02AtanRatio_exact : (q11EdgeS005G008082P02AtanReduced - (q11EdgeS005G008082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G008082P02AtanReduced * ((q11EdgeS005G008082P02AtanIndex : Rat) / 4)) = q11EdgeS005G008082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G008082P02AtanReduced = N3.frac (1529354610172845417941) (2933632821575000000000) := by simp only [q11EdgeS005G008082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G008082P02AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G008082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G008082P02AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G008082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1529354610172845417941 : Int) * 2 - (1 : Int) * 2933632821575000000000) * (2933632821575000000000 : Int) = (62538199385345417941 : Int) * 2933632821575000000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G008082P02AtanReduced - ((q11EdgeS005G008082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (62538199385345417941) (2933632821575000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5867265643150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1529354610172845417941 : Int) * (1 : Int) * (5867265643150000000000 : Int) = (1529354610172845417941 : Int) * 2933632821575000000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082P02AtanReduced * ((q11EdgeS005G008082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1529354610172845417941) (5867265643150000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (5867265643150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5867265643150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 5867265643150000000000 + (1529354610172845417941 : Int) * 1) * (5867265643150000000000 : Int) = (7396620253322845417941 : Int) * 1 * 5867265643150000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G008082P02AtanReduced * ((q11EdgeS005G008082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7396620253322845417941) (5867265643150000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5867265643150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7396620253322845417941 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7396620253322845417941 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (62538199385345417941 : Int) * 5867265643150000000000 * (7396620253322845417941 : Int) = (125076398770690835882 : Int) * 2933632821575000000000 * (7396620253322845417941 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G008082P02AtanReduced - ((q11EdgeS005G008082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G008082P02AtanReduced * ((q11EdgeS005G008082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (125076398770690835882) (7396620253322845417941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G008082P02AtanRatio = N3.frac (125076398770690835882) (7396620253322845417941) := by simp only [q11EdgeS005G008082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (7396620253322845417941 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (7396620253322845417941 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (125076398770690835882 : Int) * 7396620253322845417941 = (125076398770690835882 : Int) * 7396620253322845417941 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G008082P02AtanReduced - ((q11EdgeS005G008082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G008082P02AtanReduced * ((q11EdgeS005G008082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G008082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G008082P02AtanDown_exact : rdn q11EdgeS005G008082P02AtanRatio = q11EdgeS005G008082P02AtanDown := by
  have hBridge1 : q11EdgeS005G008082P02AtanRatio = N3.frac (125076398770690835882) (7396620253322845417941) := by simp only [q11EdgeS005G008082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (7396620253322845417941 : Nat) := by decide +kernel
  have hInt3 : (18592674775 : Int) * 7396620253322845417941 ≤ (125076398770690835882 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (125076398770690835882 : Int) * 1099511627776 < ((18592674775 : Int)+1) * 7396620253322845417941 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G008082P02AtanRatio) = N3.frac (18592674775) 1099511627776 := root129_rdn_cert (18592674775 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G008082P02AtanDown = N3.frac (18592674775) (1099511627776) := by simp only [q11EdgeS005G008082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (18592674775 : Int) * 1099511627776 = (18592674775 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G008082P02AtanRatio) = q11EdgeS005G008082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G008082P02AtanUp_exact : rup q11EdgeS005G008082P02AtanRatio = q11EdgeS005G008082P02AtanUp := by
  have hBridge1 : q11EdgeS005G008082P02AtanRatio = N3.frac (125076398770690835882) (7396620253322845417941) := by simp only [q11EdgeS005G008082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (7396620253322845417941 : Nat) := by decide +kernel
  have hInt3 : ((18592674776 : Int)-1) * 7396620253322845417941 < (125076398770690835882 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (125076398770690835882 : Int) * 1099511627776 ≤ (18592674776 : Int) * 7396620253322845417941 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G008082P02AtanRatio) = N3.frac (18592674776) 1099511627776 := root129_rup_cert (18592674776 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G008082P02AtanUp = N3.frac (2324084347) (137438953472) := by simp only [q11EdgeS005G008082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (18592674776 : Int) * 137438953472 = (2324084347 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G008082P02AtanRatio) = q11EdgeS005G008082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G008082P02AtanH0 : Rat := ((1789328628036432749475852405625231817253528873734123021772948063587484624873895283299423292714336719306694336513231281090193 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G008082P02AtanH1 : Rat := ((493328368886088715938304572686686775748170346073706746102557206565882031871766840209878339729682431 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G008082P02AtanH2 : Rat := ((1224174986148619800723102687411661323299830533617049423235090138601129507893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G008082P02AtanH3 : Rat := ((144656490507196865225040677013958596229354929043999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G008082P02AtanH4 : Rat := ((13295072827763320630062311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G008082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G008082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G008082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G008082P02AtanP1 : Rat := ((345687555288921300625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G008082P02AtanP2 : Rat := ((119499885881631021084427961704841625390625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G008082P02AtanP3 : Rat := ((41309623407726109544289260063440057773391610939373398681640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G008082P02AtanP4 : Rat := ((14280222725722837041316690767397017519490461546756689172364311414548144683837890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G008082P02AtanP5 : Rat := ((4936495283036423667606725533314693859642098145396933497260084268252091225765951935248794651031494140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G008082P02AtanP6 : Rat := ((1706484986088152911303162676461095387995868200303796638337420112701042960152480519068123484585472971009044706821441650390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G008082P02AtanH6_exact : hsum (-q11EdgeS005G008082P02AtanDown ^ 2) 6 0 = q11EdgeS005G008082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G008082P02AtanDown = N3.frac (18592674775) (1099511627776) := by simp only [q11EdgeS005G008082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18592674775 : Int) * (18592674775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (345687555288921300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanDown) = N3.frac (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P02AtanDown ^ 2) = (q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanDown) := pow_two q11EdgeS005G008082P02AtanDown
  have hBridge8 : (q11EdgeS005G008082P02AtanDown ^ 2) = N3.frac (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P02AtanDown ^ 2)) = N3.frac (-345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G008082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G008082P02AtanH5_exact : hsum (-q11EdgeS005G008082P02AtanDown ^ 2) 5 1 = q11EdgeS005G008082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G008082P02AtanDown = N3.frac (18592674775) (1099511627776) := by simp only [q11EdgeS005G008082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18592674775 : Int) * (18592674775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (345687555288921300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanDown) = N3.frac (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P02AtanDown ^ 2) = (q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanDown) := pow_two q11EdgeS005G008082P02AtanDown
  have hBridge8 : (q11EdgeS005G008082P02AtanDown ^ 2) = N3.frac (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P02AtanDown ^ 2)) = N3.frac (-345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-345687555288921300625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P02AtanDown ^ 2)) * q11EdgeS005G008082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G008082P02AtanDown ^ 2)) * q11EdgeS005G008082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G008082P02AtanDown ^ 2)) * q11EdgeS005G008082P02AtanH6)) = q11EdgeS005G008082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P02AtanDown ^ 2) 5 0 q11EdgeS005G008082P02AtanH6 q11EdgeS005G008082P02AtanH5 q11EdgeS005G008082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_135cd7f260691d84 : q11EdgeS005G008082P02AtanH4 = N3.frac (13295072827763320630062311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G008082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P02AtanH4_exact : hsum (-q11EdgeS005G008082P02AtanDown ^ 2) 4 2 = q11EdgeS005G008082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G008082P02AtanDown = N3.frac (18592674775) (1099511627776) := by simp only [q11EdgeS005G008082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18592674775 : Int) * (18592674775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (345687555288921300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanDown) = N3.frac (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P02AtanDown ^ 2) = (q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanDown) := pow_two q11EdgeS005G008082P02AtanDown
  have hBridge8 : (q11EdgeS005G008082P02AtanDown ^ 2) = N3.frac (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P02AtanDown ^ 2)) = N3.frac (-345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P02AtanH4 = N3.frac (13295072827763320630062311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_135cd7f260691d84
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-345687555288921300625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-345687555288921300625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P02AtanDown ^ 2)) * q11EdgeS005G008082P02AtanH5) = N3.frac (-345687555288921300625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-345687555288921300625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295072827763320630062311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G008082P02AtanDown ^ 2)) * q11EdgeS005G008082P02AtanH5)) = N3.frac (13295072827763320630062311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295072827763320630062311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295072827763320630062311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G008082P02AtanDown ^ 2)) * q11EdgeS005G008082P02AtanH5)) = q11EdgeS005G008082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P02AtanDown ^ 2) 4 1 q11EdgeS005G008082P02AtanH5 q11EdgeS005G008082P02AtanH4 q11EdgeS005G008082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6fcf9db0ced45ae6 : q11EdgeS005G008082P02AtanH3 = N3.frac (144656490507196865225040677013958596229354929043999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G008082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P02AtanH3_exact : hsum (-q11EdgeS005G008082P02AtanDown ^ 2) 3 3 = q11EdgeS005G008082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G008082P02AtanDown = N3.frac (18592674775) (1099511627776) := by simp only [q11EdgeS005G008082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18592674775 : Int) * (18592674775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (345687555288921300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanDown) = N3.frac (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P02AtanDown ^ 2) = (q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanDown) := pow_two q11EdgeS005G008082P02AtanDown
  have hBridge8 : (q11EdgeS005G008082P02AtanDown ^ 2) = N3.frac (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P02AtanDown ^ 2)) = N3.frac (-345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P02AtanH3 = N3.frac (144656490507196865225040677013958596229354929043999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6fcf9db0ced45ae6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P02AtanH4 = N3.frac (13295072827763320630062311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_135cd7f260691d84
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-345687555288921300625 : Int) * (13295072827763320630062311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-4595941223217668160588774993346102368913244375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P02AtanDown ^ 2)) * q11EdgeS005G008082P02AtanH4) = N3.frac (-4595941223217668160588774993346102368913244375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-4595941223217668160588774993346102368913244375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144656490507196865225040677013958596229354929043999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G008082P02AtanDown ^ 2)) * q11EdgeS005G008082P02AtanH4)) = N3.frac (144656490507196865225040677013958596229354929043999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144656490507196865225040677013958596229354929043999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144656490507196865225040677013958596229354929043999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G008082P02AtanDown ^ 2)) * q11EdgeS005G008082P02AtanH4)) = q11EdgeS005G008082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P02AtanDown ^ 2) 3 2 q11EdgeS005G008082P02AtanH4 q11EdgeS005G008082P02AtanH3 q11EdgeS005G008082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8302eb2b213d2e57 : q11EdgeS005G008082P02AtanH2 = N3.frac (1224174986148619800723102687411661323299830533617049423235090138601129507893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G008082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P02AtanH2_exact : hsum (-q11EdgeS005G008082P02AtanDown ^ 2) 2 4 = q11EdgeS005G008082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G008082P02AtanDown = N3.frac (18592674775) (1099511627776) := by simp only [q11EdgeS005G008082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18592674775 : Int) * (18592674775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (345687555288921300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanDown) = N3.frac (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P02AtanDown ^ 2) = (q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanDown) := pow_two q11EdgeS005G008082P02AtanDown
  have hBridge8 : (q11EdgeS005G008082P02AtanDown ^ 2) = N3.frac (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P02AtanDown ^ 2)) = N3.frac (-345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P02AtanH2 = N3.frac (1224174986148619800723102687411661323299830533617049423235090138601129507893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8302eb2b213d2e57
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P02AtanH3 = N3.frac (144656490507196865225040677013958596229354929043999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6fcf9db0ced45ae6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-345687555288921300625 : Int) * (144656490507196865225040677013958596229354929043999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-50005948560107935624496120636241633723161383550902948636591778931199375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P02AtanDown ^ 2)) * q11EdgeS005G008082P02AtanH3) = N3.frac (-50005948560107935624496120636241633723161383550902948636591778931199375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-50005948560107935624496120636241633723161383550902948636591778931199375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224174986148619800723102687411661323299830533617049423235090138601129507893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G008082P02AtanDown ^ 2)) * q11EdgeS005G008082P02AtanH3)) = N3.frac (1224174986148619800723102687411661323299830533617049423235090138601129507893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224174986148619800723102687411661323299830533617049423235090138601129507893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224174986148619800723102687411661323299830533617049423235090138601129507893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G008082P02AtanDown ^ 2)) * q11EdgeS005G008082P02AtanH3)) = q11EdgeS005G008082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P02AtanDown ^ 2) 2 3 q11EdgeS005G008082P02AtanH3 q11EdgeS005G008082P02AtanH2 q11EdgeS005G008082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_654d04b4e855678b : q11EdgeS005G008082P02AtanH1 = N3.frac (493328368886088715938304572686686775748170346073706746102557206565882031871766840209878339729682431) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G008082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P02AtanH1_exact : hsum (-q11EdgeS005G008082P02AtanDown ^ 2) 1 5 = q11EdgeS005G008082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G008082P02AtanDown = N3.frac (18592674775) (1099511627776) := by simp only [q11EdgeS005G008082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18592674775 : Int) * (18592674775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (345687555288921300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanDown) = N3.frac (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P02AtanDown ^ 2) = (q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanDown) := pow_two q11EdgeS005G008082P02AtanDown
  have hBridge8 : (q11EdgeS005G008082P02AtanDown ^ 2) = N3.frac (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P02AtanDown ^ 2)) = N3.frac (-345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P02AtanH1 = N3.frac (493328368886088715938304572686686775748170346073706746102557206565882031871766840209878339729682431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_654d04b4e855678b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P02AtanH2 = N3.frac (1224174986148619800723102687411661323299830533617049423235090138601129507893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8302eb2b213d2e57
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-345687555288921300625 : Int) * (1224174986148619800723102687411661323299830533617049423235090138601129507893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-84636411641513094945441438479762725054398590680043755209404841050724783561126845425902352666625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P02AtanDown ^ 2)) * q11EdgeS005G008082P02AtanH2) = N3.frac (-84636411641513094945441438479762725054398590680043755209404841050724783561126845425902352666625) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-84636411641513094945441438479762725054398590680043755209404841050724783561126845425902352666625 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493328368886088715938304572686686775748170346073706746102557206565882031871766840209878339729682431 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G008082P02AtanDown ^ 2)) * q11EdgeS005G008082P02AtanH2)) = N3.frac (493328368886088715938304572686686775748170346073706746102557206565882031871766840209878339729682431) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493328368886088715938304572686686775748170346073706746102557206565882031871766840209878339729682431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493328368886088715938304572686686775748170346073706746102557206565882031871766840209878339729682431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G008082P02AtanDown ^ 2)) * q11EdgeS005G008082P02AtanH2)) = q11EdgeS005G008082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P02AtanDown ^ 2) 1 4 q11EdgeS005G008082P02AtanH2 q11EdgeS005G008082P02AtanH1 q11EdgeS005G008082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_170e743efb3fbaad : q11EdgeS005G008082P02AtanH0 = N3.frac (1789328628036432749475852405625231817253528873734123021772948063587484624873895283299423292714336719306694336513231281090193) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G008082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P02AtanH0_exact : hsum (-q11EdgeS005G008082P02AtanDown ^ 2) 0 6 = q11EdgeS005G008082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G008082P02AtanDown = N3.frac (18592674775) (1099511627776) := by simp only [q11EdgeS005G008082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18592674775 : Int) * (18592674775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (345687555288921300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanDown) = N3.frac (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P02AtanDown ^ 2) = (q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanDown) := pow_two q11EdgeS005G008082P02AtanDown
  have hBridge8 : (q11EdgeS005G008082P02AtanDown ^ 2) = N3.frac (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P02AtanDown ^ 2)) = N3.frac (-345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P02AtanH0 = N3.frac (1789328628036432749475852405625231817253528873734123021772948063587484624873895283299423292714336719306694336513231281090193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_170e743efb3fbaad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P02AtanH1 = N3.frac (493328368886088715938304572686686775748170346073706746102557206565882031871766840209878339729682431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_654d04b4e855678b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-345687555288921300625 : Int) * (493328368886088715938304572686686775748170346073706746102557206565882031871766840209878339729682431 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-170537477794903155699580572855411656957240696528872618698870495184177183775664578920937108798797878386561663882731819375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P02AtanDown ^ 2)) * q11EdgeS005G008082P02AtanH1) = N3.frac (-170537477794903155699580572855411656957240696528872618698870495184177183775664578920937108798797878386561663882731819375) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-170537477794903155699580572855411656957240696528872618698870495184177183775664578920937108798797878386561663882731819375 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789328628036432749475852405625231817253528873734123021772948063587484624873895283299423292714336719306694336513231281090193 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G008082P02AtanDown ^ 2)) * q11EdgeS005G008082P02AtanH1)) = N3.frac (1789328628036432749475852405625231817253528873734123021772948063587484624873895283299423292714336719306694336513231281090193) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789328628036432749475852405625231817253528873734123021772948063587484624873895283299423292714336719306694336513231281090193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789328628036432749475852405625231817253528873734123021772948063587484624873895283299423292714336719306694336513231281090193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G008082P02AtanDown ^ 2)) * q11EdgeS005G008082P02AtanH1)) = q11EdgeS005G008082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P02AtanDown ^ 2) 0 5 q11EdgeS005G008082P02AtanH1 q11EdgeS005G008082P02AtanH0 q11EdgeS005G008082P02AtanH1_exact hBridge33
theorem q11EdgeS005G008082P02AtanP0_exact : (q11EdgeS005G008082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G008082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G008082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G008082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_38c1e20a1d0b1401 : q11EdgeS005G008082P02AtanP1 = N3.frac (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G008082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P02AtanP1_exact : (q11EdgeS005G008082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G008082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G008082P02AtanP1 = N3.frac (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_38c1e20a1d0b1401
  have hBridge2 : q11EdgeS005G008082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P02AtanDown = N3.frac (18592674775) (1099511627776) := by simp only [q11EdgeS005G008082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18592674775 : Int) * (18592674775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (345687555288921300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanDown) = N3.frac (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P02AtanDown ^ 2) = (q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanDown) := pow_two q11EdgeS005G008082P02AtanDown
  have hBridge10 : (q11EdgeS005G008082P02AtanDown ^ 2) = N3.frac (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (345687555288921300625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (345687555288921300625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P02AtanP0 * (q11EdgeS005G008082P02AtanDown ^ 2)) = N3.frac (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (345687555288921300625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (345687555288921300625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P02AtanP0 * (q11EdgeS005G008082P02AtanDown ^ 2)) = q11EdgeS005G008082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P02AtanDown ^ 2) 0 q11EdgeS005G008082P02AtanP0 q11EdgeS005G008082P02AtanP1 q11EdgeS005G008082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cf7ab5036583c8d2 : q11EdgeS005G008082P02AtanP2 = N3.frac (119499885881631021084427961704841625390625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G008082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P02AtanP2_exact : (q11EdgeS005G008082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G008082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G008082P02AtanP2 = N3.frac (119499885881631021084427961704841625390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cf7ab5036583c8d2
  have hBridge2 : q11EdgeS005G008082P02AtanP1 = N3.frac (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_38c1e20a1d0b1401
  have hBridge3 : q11EdgeS005G008082P02AtanDown = N3.frac (18592674775) (1099511627776) := by simp only [q11EdgeS005G008082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18592674775 : Int) * (18592674775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (345687555288921300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanDown) = N3.frac (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P02AtanDown ^ 2) = (q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanDown) := pow_two q11EdgeS005G008082P02AtanDown
  have hBridge10 : (q11EdgeS005G008082P02AtanDown ^ 2) = N3.frac (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (345687555288921300625 : Int) * (345687555288921300625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (119499885881631021084427961704841625390625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P02AtanP1 * (q11EdgeS005G008082P02AtanDown ^ 2)) = N3.frac (119499885881631021084427961704841625390625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (119499885881631021084427961704841625390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (119499885881631021084427961704841625390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P02AtanP1 * (q11EdgeS005G008082P02AtanDown ^ 2)) = q11EdgeS005G008082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P02AtanDown ^ 2) 1 q11EdgeS005G008082P02AtanP1 q11EdgeS005G008082P02AtanP2 q11EdgeS005G008082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_865f7bac7a89deb2 : q11EdgeS005G008082P02AtanP3 = N3.frac (41309623407726109544289260063440057773391610939373398681640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G008082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P02AtanP3_exact : (q11EdgeS005G008082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G008082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G008082P02AtanP3 = N3.frac (41309623407726109544289260063440057773391610939373398681640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_865f7bac7a89deb2
  have hBridge2 : q11EdgeS005G008082P02AtanP2 = N3.frac (119499885881631021084427961704841625390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cf7ab5036583c8d2
  have hBridge3 : q11EdgeS005G008082P02AtanDown = N3.frac (18592674775) (1099511627776) := by simp only [q11EdgeS005G008082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18592674775 : Int) * (18592674775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (345687555288921300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanDown) = N3.frac (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P02AtanDown ^ 2) = (q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanDown) := pow_two q11EdgeS005G008082P02AtanDown
  have hBridge10 : (q11EdgeS005G008082P02AtanDown ^ 2) = N3.frac (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (119499885881631021084427961704841625390625 : Int) * (345687555288921300625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (41309623407726109544289260063440057773391610939373398681640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P02AtanP2 * (q11EdgeS005G008082P02AtanDown ^ 2)) = N3.frac (41309623407726109544289260063440057773391610939373398681640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41309623407726109544289260063440057773391610939373398681640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (41309623407726109544289260063440057773391610939373398681640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P02AtanP2 * (q11EdgeS005G008082P02AtanDown ^ 2)) = q11EdgeS005G008082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P02AtanDown ^ 2) 2 q11EdgeS005G008082P02AtanP2 q11EdgeS005G008082P02AtanP3 q11EdgeS005G008082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_860b447345beba8b : q11EdgeS005G008082P02AtanP4 = N3.frac (14280222725722837041316690767397017519490461546756689172364311414548144683837890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G008082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P02AtanP4_exact : (q11EdgeS005G008082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G008082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G008082P02AtanP4 = N3.frac (14280222725722837041316690767397017519490461546756689172364311414548144683837890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_860b447345beba8b
  have hBridge2 : q11EdgeS005G008082P02AtanP3 = N3.frac (41309623407726109544289260063440057773391610939373398681640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_865f7bac7a89deb2
  have hBridge3 : q11EdgeS005G008082P02AtanDown = N3.frac (18592674775) (1099511627776) := by simp only [q11EdgeS005G008082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18592674775 : Int) * (18592674775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (345687555288921300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanDown) = N3.frac (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P02AtanDown ^ 2) = (q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanDown) := pow_two q11EdgeS005G008082P02AtanDown
  have hBridge10 : (q11EdgeS005G008082P02AtanDown ^ 2) = N3.frac (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41309623407726109544289260063440057773391610939373398681640625 : Int) * (345687555288921300625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (14280222725722837041316690767397017519490461546756689172364311414548144683837890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P02AtanP3 * (q11EdgeS005G008082P02AtanDown ^ 2)) = N3.frac (14280222725722837041316690767397017519490461546756689172364311414548144683837890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14280222725722837041316690767397017519490461546756689172364311414548144683837890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (14280222725722837041316690767397017519490461546756689172364311414548144683837890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P02AtanP3 * (q11EdgeS005G008082P02AtanDown ^ 2)) = q11EdgeS005G008082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P02AtanDown ^ 2) 3 q11EdgeS005G008082P02AtanP3 q11EdgeS005G008082P02AtanP4 q11EdgeS005G008082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_df43c3a3adc2dbe7 : q11EdgeS005G008082P02AtanP5 = N3.frac (4936495283036423667606725533314693859642098145396933497260084268252091225765951935248794651031494140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G008082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P02AtanP5_exact : (q11EdgeS005G008082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G008082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G008082P02AtanP5 = N3.frac (4936495283036423667606725533314693859642098145396933497260084268252091225765951935248794651031494140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_df43c3a3adc2dbe7
  have hBridge2 : q11EdgeS005G008082P02AtanP4 = N3.frac (14280222725722837041316690767397017519490461546756689172364311414548144683837890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_860b447345beba8b
  have hBridge3 : q11EdgeS005G008082P02AtanDown = N3.frac (18592674775) (1099511627776) := by simp only [q11EdgeS005G008082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18592674775 : Int) * (18592674775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (345687555288921300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanDown) = N3.frac (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P02AtanDown ^ 2) = (q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanDown) := pow_two q11EdgeS005G008082P02AtanDown
  have hBridge10 : (q11EdgeS005G008082P02AtanDown ^ 2) = N3.frac (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14280222725722837041316690767397017519490461546756689172364311414548144683837890625 : Int) * (345687555288921300625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4936495283036423667606725533314693859642098145396933497260084268252091225765951935248794651031494140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P02AtanP4 * (q11EdgeS005G008082P02AtanDown ^ 2)) = N3.frac (4936495283036423667606725533314693859642098145396933497260084268252091225765951935248794651031494140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4936495283036423667606725533314693859642098145396933497260084268252091225765951935248794651031494140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4936495283036423667606725533314693859642098145396933497260084268252091225765951935248794651031494140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P02AtanP4 * (q11EdgeS005G008082P02AtanDown ^ 2)) = q11EdgeS005G008082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P02AtanDown ^ 2) 4 q11EdgeS005G008082P02AtanP4 q11EdgeS005G008082P02AtanP5 q11EdgeS005G008082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_297ccd6d4bde5dc0 : q11EdgeS005G008082P02AtanP6 = N3.frac (1706484986088152911303162676461095387995868200303796638337420112701042960152480519068123484585472971009044706821441650390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G008082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P02AtanP6_exact : (q11EdgeS005G008082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G008082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G008082P02AtanP6 = N3.frac (1706484986088152911303162676461095387995868200303796638337420112701042960152480519068123484585472971009044706821441650390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_297ccd6d4bde5dc0
  have hBridge2 : q11EdgeS005G008082P02AtanP5 = N3.frac (4936495283036423667606725533314693859642098145396933497260084268252091225765951935248794651031494140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_df43c3a3adc2dbe7
  have hBridge3 : q11EdgeS005G008082P02AtanDown = N3.frac (18592674775) (1099511627776) := by simp only [q11EdgeS005G008082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18592674775 : Int) * (18592674775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (345687555288921300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanDown) = N3.frac (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P02AtanDown ^ 2) = (q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanDown) := pow_two q11EdgeS005G008082P02AtanDown
  have hBridge10 : (q11EdgeS005G008082P02AtanDown ^ 2) = N3.frac (345687555288921300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4936495283036423667606725533314693859642098145396933497260084268252091225765951935248794651031494140625 : Int) * (345687555288921300625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1706484986088152911303162676461095387995868200303796638337420112701042960152480519068123484585472971009044706821441650390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P02AtanP5 * (q11EdgeS005G008082P02AtanDown ^ 2)) = N3.frac (1706484986088152911303162676461095387995868200303796638337420112701042960152480519068123484585472971009044706821441650390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1706484986088152911303162676461095387995868200303796638337420112701042960152480519068123484585472971009044706821441650390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1706484986088152911303162676461095387995868200303796638337420112701042960152480519068123484585472971009044706821441650390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P02AtanP5 * (q11EdgeS005G008082P02AtanDown ^ 2)) = q11EdgeS005G008082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P02AtanDown ^ 2) 5 q11EdgeS005G008082P02AtanP5 q11EdgeS005G008082P02AtanP6 q11EdgeS005G008082P02AtanP5_exact hBridge19
def q11EdgeS005G008082P02AtanSeries : QI := ⟨((522847443041459156891395858922085235406622614510601951184032000862940423080001635907625916637311776798225236319418539833614382470658638430946979204647660021725 : Rat) / (9009 * 2 ^ 520)), ((522847443069582989581236608109413738643041865926441362387862839789488498212539373387784225262221740320339207220738974926637515238462598919844547436246930561059 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G008082P02AtanShifted : QI := ⟨((7085791516738041426055997227996541561428598341685999600513575689892060133520854092257114716394739142354115451400313439302233414245956201879025530434967687026221405114778819713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1417158303350290382905669205564002033551279362967374704472281198067146042583721284810757849656218022067558094781661041926906182590027086896603387206010565657024575413675876531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G008082P02AtanPositive : QI := ⟨((7085791516738041426055997227996541561428598341685999600513575689892060133520854092257114716394739142354115451400313439302233414245956201879025530434967687026221405114778819713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1417158303350290382905669205564002033551279362967374704472281198067146042583721284810757849656218022067558094781661041926906182590027086896603387206010565657024575413675876531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G008082P02AtanValue : QI := ⟨((264188420099 : Rat) / 549755813888), ((66047105025 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_c6f45c81a26f8385 : q11EdgeS005G008082P02AtanSeries.lo = N3.frac (522847443041459156891395858922085235406622614510601951184032000862940423080001635907625916637311776798225236319418539833614382470658638430946979204647660021725) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b159c34fbe4cbe17 : q11EdgeS005G008082P02AtanSeries.hi = N3.frac (522847443069582989581236608109413738643041865926441362387862839789488498212539373387784225262221740320339207220738974926637515238462598919844547436246930561059) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P02AtanSeries_exact : atser q11EdgeS005G008082P02AtanRatio = q11EdgeS005G008082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G008082P02AtanRatio q11EdgeS005G008082P02AtanDown q11EdgeS005G008082P02AtanUp q11EdgeS005G008082P02AtanH0 q11EdgeS005G008082P02AtanP6 q11EdgeS005G008082P02AtanSeries
    q11EdgeS005G008082P02AtanDown_exact q11EdgeS005G008082P02AtanUp_exact q11EdgeS005G008082P02AtanH0_exact q11EdgeS005G008082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P02AtanDown = N3.frac (18592674775) (1099511627776) := by simp only [q11EdgeS005G008082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G008082P02AtanUp = N3.frac (2324084347) (137438953472) := by simp only [q11EdgeS005G008082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G008082P02AtanH0 = N3.frac (1789328628036432749475852405625231817253528873734123021772948063587484624873895283299423292714336719306694336513231281090193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_170e743efb3fbaad
  have hBridge7 : q11EdgeS005G008082P02AtanP6 = N3.frac (1706484986088152911303162676461095387995868200303796638337420112701042960152480519068123484585472971009044706821441650390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_297ccd6d4bde5dc0
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (18592674775 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G008082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (18592674775 : Int) * (1789328628036432749475852405625231817253528873734123021772948063587484624873895283299423292714336719306694336513231281090193 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (33268405246678340962163575493691315712177096070410589163664667239248121390593210389792666226497289601909831279124916693666565890981575 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanH0) = N3.frac (33268405246678340962163575493691315712177096070410589163664667239248121390593210389792666226497289601909831279124916693666565890981575) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18592674775 : Int) * (1706484986088152911303162676461095387995868200303796638337420112701042960152480519068123484585472971009044706821441650390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (31728120354757426560329125072359694489259616492013047094345948867994338561418354700556806018437424639524171817366288602352142333984375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanP6) = N3.frac (31728120354757426560329125072359694489259616492013047094345948867994338561418354700556806018437424639524171817366288602352142333984375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (31728120354757426560329125072359694489259616492013047094345948867994338561418354700556806018437424639524171817366288602352142333984375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (31728120354757426560329125072359694489259616492013047094345948867994338561418354700556806018437424639524171817366288602352142333984375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanP6) / (13 : Rat)) = N3.frac (31728120354757426560329125072359694489259616492013047094345948867994338561418354700556806018437424639524171817366288602352142333984375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((33268405246678340962163575493691315712177096070410589163664667239248121390593210389792666226497289601909831279124916693666565890981575 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (31728120354757426560329125072359694489259616492013047094345948867994338561418354700556806018437424639524171817366288602352142333984375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (522847443041459156891395858922085235406622614510601951184032000862940423080001635907625916637311776798225236319418539833614382470658638430946979204647660021725 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanH0) - ((q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanP6) / (13 : Rat))) = N3.frac (522847443041459156891395858922085235406622614510601951184032000862940423080001635907625916637311776798225236319418539833614382470658638430946979204647660021725) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((33268405246678340962163575493691315712177096070410589163664667239248121390593210389792666226497289601909831279124916693666565890981575 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (31728120354757426560329125072359694489259616492013047094345948867994338561418354700556806018437424639524171817366288602352142333984375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (522847443041459156891439834096896929199835230677952241720594114691398353163274399392756956790557902637840208052560094104164762972797508106949839273922562365475 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanH0) + ((q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanP6) / (13 : Rat))) = N3.frac (522847443041459156891439834096896929199835230677952241720594114691398353163274399392756956790557902637840208052560094104164762972797508106949839273922562365475) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((2324084347 : Int) * 1099511627776 - (18592674775 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G008082P02AtanUp - q11EdgeS005G008082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((522847443041459156891439834096896929199835230677952241720594114691398353163274399392756956790557902637840208052560094104164762972797508106949839273922562365475 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (522847443069582989581236608109413738643041865926441362387862839789488498212539373387784225262221740320339207220738974926637515238462598919844547436246930561059 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanH0) + ((q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G008082P02AtanUp - q11EdgeS005G008082P02AtanDown)) = N3.frac (522847443069582989581236608109413738643041865926441362387862839789488498212539373387784225262221740320339207220738974926637515238462598919844547436246930561059) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G008082P02AtanSeries.lo = N3.frac (522847443041459156891395858922085235406622614510601951184032000862940423080001635907625916637311776798225236319418539833614382470658638430946979204647660021725) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6f45c81a26f8385
  have hBridge52 : q11EdgeS005G008082P02AtanSeries.hi = N3.frac (522847443069582989581236608109413738643041865926441362387862839789488498212539373387784225262221740320339207220738974926637515238462598919844547436246930561059) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b159c34fbe4cbe17
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (522847443041459156891395858922085235406622614510601951184032000862940423080001635907625916637311776798225236319418539833614382470658638430946979204647660021725 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (522847443041459156891395858922085235406622614510601951184032000862940423080001635907625916637311776798225236319418539833614382470658638430946979204647660021725 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanH0) - ((q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanP6) / (13 : Rat))) = q11EdgeS005G008082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (522847443069582989581236608109413738643041865926441362387862839789488498212539373387784225262221740320339207220738974926637515238462598919844547436246930561059 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (522847443069582989581236608109413738643041865926441362387862839789488498212539373387784225262221740320339207220738974926637515238462598919844547436246930561059 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanH0) + ((q11EdgeS005G008082P02AtanDown * q11EdgeS005G008082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G008082P02AtanUp - q11EdgeS005G008082P02AtanDown)) = q11EdgeS005G008082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b061c0c17f35b0f7 : q11EdgeS005G008082P02AtanShifted.lo = N3.frac (7085791516738041426055997227996541561428598341685999600513575689892060133520854092257114716394739142354115451400313439302233414245956201879025530434967687026221405114778819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4c6b9565b668f8a2 : q11EdgeS005G008082P02AtanShifted.hi = N3.frac (1417158303350290382905669205564002033551279362967374704472281198067146042583721284810757849656218022067558094781661041926906182590027086896603387206010565657024575413675876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P02AtanShifted_exact : atanS q11EdgeS005G008082P02AtanReduced = q11EdgeS005G008082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G008082P02AtanReduced q11EdgeS005G008082P02AtanRatio q11EdgeS005G008082P02AtanIndex q11EdgeS005G008082P02AtanSeries q11EdgeS005G008082P02AtanShifted
    q11EdgeS005G008082P02AtanIndex_exact q11EdgeS005G008082P02AtanRatio_exact q11EdgeS005G008082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G008082P02AtanSeries.lo = N3.frac (522847443041459156891395858922085235406622614510601951184032000862940423080001635907625916637311776798225236319418539833614382470658638430946979204647660021725) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6f45c81a26f8385
  have hBridge9 : q11EdgeS005G008082P02AtanSeries.hi = N3.frac (522847443069582989581236608109413738643041865926441362387862839789488498212539373387784225262221740320339207220738974926637515238462598919844547436246930561059) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b159c34fbe4cbe17
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (522847443041459156891395858922085235406622614510601951184032000862940423080001635907625916637311776798225236319418539833614382470658638430946979204647660021725 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (7085791516738041426055997227996541561428598341685999600513575689892060133520854092257114716394739142354115451400313439302233414245956201879025530434967687026221405114778819713 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G008082P02AtanSeries.lo) = N3.frac (7085791516738041426055997227996541561428598341685999600513575689892060133520854092257114716394739142354115451400313439302233414245956201879025530434967687026221405114778819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (522847443069582989581236608109413738643041865926441362387862839789488498212539373387784225262221740320339207220738974926637515238462598919844547436246930561059 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1417158303350290382905669205564002033551279362967374704472281198067146042583721284810757849656218022067558094781661041926906182590027086896603387206010565657024575413675876531 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G008082P02AtanSeries.hi) = N3.frac (1417158303350290382905669205564002033551279362967374704472281198067146042583721284810757849656218022067558094781661041926906182590027086896603387206010565657024575413675876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G008082P02AtanShifted.lo = N3.frac (7085791516738041426055997227996541561428598341685999600513575689892060133520854092257114716394739142354115451400313439302233414245956201879025530434967687026221405114778819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b061c0c17f35b0f7
  have hBridge21 : q11EdgeS005G008082P02AtanShifted.hi = N3.frac (1417158303350290382905669205564002033551279362967374704472281198067146042583721284810757849656218022067558094781661041926906182590027086896603387206010565657024575413675876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c6b9565b668f8a2
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (7085791516738041426055997227996541561428598341685999600513575689892060133520854092257114716394739142354115451400313439302233414245956201879025530434967687026221405114778819713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7085791516738041426055997227996541561428598341685999600513575689892060133520854092257114716394739142354115451400313439302233414245956201879025530434967687026221405114778819713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G008082P02AtanSeries.lo) = q11EdgeS005G008082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1417158303350290382905669205564002033551279362967374704472281198067146042583721284810757849656218022067558094781661041926906182590027086896603387206010565657024575413675876531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1417158303350290382905669205564002033551279362967374704472281198067146042583721284810757849656218022067558094781661041926906182590027086896603387206010565657024575413675876531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G008082P02AtanSeries.hi) = q11EdgeS005G008082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G008082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a986458f6440ba03 : q11EdgeS005G008082P02AtanPositive.lo = N3.frac (7085791516738041426055997227996541561428598341685999600513575689892060133520854092257114716394739142354115451400313439302233414245956201879025530434967687026221405114778819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f340636cba4b844a : q11EdgeS005G008082P02AtanPositive.hi = N3.frac (1417158303350290382905669205564002033551279362967374704472281198067146042583721284810757849656218022067558094781661041926906182590027086896603387206010565657024575413675876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P02AtanPositive_exact : atanP q11EdgeS005G008082P02AtanMagnitude = q11EdgeS005G008082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G008082P02AtanMagnitude q11EdgeS005G008082P02AtanReduced q11EdgeS005G008082P02AtanShifted q11EdgeS005G008082P02AtanPositive
    q11EdgeS005G008082P02AtanReduced_exact q11EdgeS005G008082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P02AtanMagnitude = N3.frac (1529354610172845417941) (2933632821575000000000) := by simp only [q11EdgeS005G008082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (1529354610172845417941 : Int) * 1 ≤ (1 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G008082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082P02AtanShifted.lo = N3.frac (7085791516738041426055997227996541561428598341685999600513575689892060133520854092257114716394739142354115451400313439302233414245956201879025530434967687026221405114778819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b061c0c17f35b0f7
  have hBridge10 : q11EdgeS005G008082P02AtanShifted.hi = N3.frac (1417158303350290382905669205564002033551279362967374704472281198067146042583721284810757849656218022067558094781661041926906182590027086896603387206010565657024575413675876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c6b9565b668f8a2
  have hBridge11 : q11EdgeS005G008082P02AtanPositive.lo = N3.frac (7085791516738041426055997227996541561428598341685999600513575689892060133520854092257114716394739142354115451400313439302233414245956201879025530434967687026221405114778819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a986458f6440ba03
  have hBridge12 : q11EdgeS005G008082P02AtanPositive.hi = N3.frac (1417158303350290382905669205564002033551279362967374704472281198067146042583721284810757849656218022067558094781661041926906182590027086896603387206010565657024575413675876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f340636cba4b844a
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (7085791516738041426055997227996541561428598341685999600513575689892060133520854092257114716394739142354115451400313439302233414245956201879025530434967687026221405114778819713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7085791516738041426055997227996541561428598341685999600513575689892060133520854092257114716394739142354115451400313439302233414245956201879025530434967687026221405114778819713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G008082P02AtanShifted.lo = q11EdgeS005G008082P02AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (1417158303350290382905669205564002033551279362967374704472281198067146042583721284810757849656218022067558094781661041926906182590027086896603387206010565657024575413675876531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1417158303350290382905669205564002033551279362967374704472281198067146042583721284810757849656218022067558094781661041926906182590027086896603387206010565657024575413675876531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G008082P02AtanShifted.hi = q11EdgeS005G008082P02AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G008082P02AtanValue_exact : atanI q11EdgeS005G008082P02AtanArgument = q11EdgeS005G008082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G008082P02AtanArgument q11EdgeS005G008082P02AtanMagnitude q11EdgeS005G008082P02AtanPositive q11EdgeS005G008082P02AtanValue
    q11EdgeS005G008082P02AtanMagnitude_exact q11EdgeS005G008082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P02AtanArgument = N3.frac (1529354610172845417941) (2933632821575000000000) := by simp only [q11EdgeS005G008082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 2933632821575000000000 ≤ (1529354610172845417941 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G008082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082P02AtanPositive.lo = N3.frac (7085791516738041426055997227996541561428598341685999600513575689892060133520854092257114716394739142354115451400313439302233414245956201879025530434967687026221405114778819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a986458f6440ba03
  have hBridge10 : q11EdgeS005G008082P02AtanPositive.hi = N3.frac (1417158303350290382905669205564002033551279362967374704472281198067146042583721284810757849656218022067558094781661041926906182590027086896603387206010565657024575413675876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f340636cba4b844a
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (528376840198 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (7085791516738041426055997227996541561428598341685999600513575689892060133520854092257114716394739142354115451400313439302233414245956201879025530434967687026221405114778819713 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9530761663570627120539085962686097109806556873740957523322439574160681929500465496313370816770467755929317552942627433066218493676466147611156150632983916324392176848667148288 rfl
  have hInt13 : (7085791516738041426055997227996541561428598341685999600513575689892060133520854092257114716394739142354115451400313439302233414245956201879025530434967687026221405114778819713 : Int) * 1099511627776 < ((528376840198 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5214226329697543932935327026673823271353307222660027820905046393428352756404391036158319314111567519956851515709966906794800638434474605397562201893360275675607823151332851711 rfl
  have hBridge14 : (rdn q11EdgeS005G008082P02AtanPositive.lo) = N3.frac (528376840198) 1099511627776 := root129_rdn_cert (528376840198 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((528376840200 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (1417158303350290382905669205564002033551279362967374704472281198067146042583721284810757849656218022067558094781661041926906182590027086896603387206010565657024575413675876531 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1906152335961193705401324352647601956250302045039375118745955520140295066611373236377249866090443414479723570233280063866111619206929391033747081798459000326031576263406125055 rfl
  have hInt17 : (1417158303350290382905669205564002033551279362967374704472281198067146042583721284810757849656218022067558094781661041926906182590027086896603387206010565657024575413675876531 : Int) * 1099511627776 ≤ (528376840200 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1042845262692440505293558245224382119981670774240821950099541673377511870569598070117088160085963640697510243497238804106092207215258759567996588706809838073968423736593874944 rfl
  have hBridge18 : (rup q11EdgeS005G008082P02AtanPositive.hi) = N3.frac (528376840200) 1099511627776 := root129_rup_cert (528376840200 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G008082P02AtanValue.lo = N3.frac (264188420099) (549755813888) := by simp only [q11EdgeS005G008082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G008082P02AtanValue.hi = N3.frac (66047105025) (137438953472) := by simp only [q11EdgeS005G008082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (528376840198 : Int) * 549755813888 = (264188420099 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G008082P02AtanPositive.lo) = q11EdgeS005G008082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (528376840200 : Int) * 137438953472 = (66047105025 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G008082P02AtanPositive.hi) = q11EdgeS005G008082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G008082P02 : EV := ⟨⟨((58104891571 : Rat) / 549755813888), ((58104891573 : Rat) / 549755813888)⟩, ⟨((140357636883 : Rat) / 549755813888), ((280715273767 : Rat) / 1099511627776)⟩, ⟨((264188420099 : Rat) / 549755813888), ((66047105025 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G008082P02AtU_exact : edge q11EdgeS005G008082P02U q11EdgeS005G008082Y = q11EdgeS005G008082P02 := by
  refine q11Edge082_exact q11EdgeS005G008082P02U q11EdgeS005G008082Y q11EdgeS005G008082P02LogArgument q11EdgeS005G008082P02AtanArgument q11EdgeS005G008082P02LogValue q11EdgeS005G008082P02AtanValue q11EdgeS005G008082P02
    q11EdgeS005G008082P02LogArgument_exact q11EdgeS005G008082P02AtanArgument_exact q11EdgeS005G008082P02LogValue_exact q11EdgeS005G008082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P02U = N3.frac (1529354610172845417941) (2562896631539764045000) := by simp only [q11EdgeS005G008082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 2562896631539764045000 ≤ (1529354610172845417941 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G008082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (512579326307952809 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 512579326307952809 ≤ (586726564315000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G008082P02LogValue.lo = N3.frac (140357636883) (274877906944) := by simp only [q11EdgeS005G008082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G008082P02LogValue.hi = N3.frac (280715273767) (549755813888) := by simp only [q11EdgeS005G008082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (140357636883 : Int) * (549755813888 : Int) = (140357636883 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P02LogValue.lo) = N3.frac (140357636883) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (280715273767 : Int) * (1099511627776 : Int) = (280715273767 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P02LogValue.hi) = N3.frac (280715273767) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G008082P02AtanValue.lo = N3.frac (264188420099) (549755813888) := by simp only [q11EdgeS005G008082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G008082P02AtanValue.hi = N3.frac (66047105025) (137438953472) := by simp only [q11EdgeS005G008082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((140357636883 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-409398177005 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P02LogValue.lo) - (1 : Rat)) = N3.frac (-409398177005) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (281793464716591326638890811392000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1529354610172845417941 : Int) * (-409398177005 : Int) * (281793464716591326638890811392000 : Int) = (-125222997879791068411742544129341 : Int) * 2562896631539764045000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P02LogValue.lo) - (1 : Rat))) = N3.frac (-125222997879791068411742544129341) (281793464716591326638890811392000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (4403022886196739478732668928 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (586726564315000000 : Int) * (264188420099 : Int) * (4403022886196739478732668928 : Int) = (2421974438382721283862265625 : Int) * 512579326307952809 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G008082Y * q11EdgeS005G008082P02AtanValue.lo) = N3.frac (2421974438382721283862265625) (4403022886196739478732668928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (281793464716591326638890811392000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (4403022886196739478732668928 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (281793464716591326638890811392000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-125222997879791068411742544129341 : Int) * 4403022886196739478732668928 + (2421974438382721283862265625 : Int) * 281793464716591326638890811392000) * (281793464716591326638890811392000 : Int) = (29783366176703093755442455870659 : Int) * 281793464716591326638890811392000 * 4403022886196739478732668928 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P02AtanValue.lo)) = N3.frac (29783366176703093755442455870659) (281793464716591326638890811392000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((280715273767 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-818796354009 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P02LogValue.hi) - (1 : Rat)) = N3.frac (-818796354009) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2817934647165913266388908113920000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1529354610172845417941 : Int) * (-818796354009 : Int) * (2817934647165913266388908113920000 : Int) = (-1252229978796381329507252595875469 : Int) * 2562896631539764045000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1252229978796381329507252595875469) (2817934647165913266388908113920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1100755721549184869683167232 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (586726564315000000 : Int) * (66047105025 : Int) * (1100755721549184869683167232 : Int) = (605493609597972221607421875 : Int) * 512579326307952809 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G008082Y * q11EdgeS005G008082P02AtanValue.hi) = N3.frac (605493609597972221607421875) (1100755721549184869683167232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2817934647165913266388908113920000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1100755721549184869683167232 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2817934647165913266388908113920000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-1252229978796381329507252595875469 : Int) * 1100755721549184869683167232 + (605493609597972221607421875 : Int) * 2817934647165913266388908113920000) * (2817934647165913266388908113920000 : Int) = (297833661774427557807747404124531 : Int) * 2817934647165913266388908113920000 * 1100755721549184869683167232 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P02AtanValue.hi)) = N3.frac (297833661774427557807747404124531) (2817934647165913266388908113920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (281793464716591326638890811392000 : Nat) := by decide +kernel
  have hInt79 : (116209783142 : Int) * 281793464716591326638890811392000 ≤ (29783366176703093755442455870659 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (29783366176703093755442455870659 : Int) * 1099511627776 < ((116209783142 : Int)+1) * 281793464716591326638890811392000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P02AtanValue.lo))) = N3.frac (116209783142) 1099511627776 := root129_rdn_cert (116209783142 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2817934647165913266388908113920000 : Nat) := by decide +kernel
  have hInt83 : ((116209783146 : Int)-1) * 2817934647165913266388908113920000 < (297833661774427557807747404124531 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (297833661774427557807747404124531 : Int) * 1099511627776 ≤ (116209783146 : Int) * 2817934647165913266388908113920000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P02AtanValue.hi))) = N3.frac (116209783146) 1099511627776 := root129_rup_cert (116209783146 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G008082P02.g.lo = N3.frac (58104891571) (549755813888) := by simp only [q11EdgeS005G008082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (116209783142 : Int) * 549755813888 = (58104891571 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P02AtanValue.lo))) = q11EdgeS005G008082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G008082P02.g.hi = N3.frac (58104891573) (549755813888) := by simp only [q11EdgeS005G008082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (116209783146 : Int) * 549755813888 = (58104891573 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G008082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P02AtanValue.hi))) = q11EdgeS005G008082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G008082P02.l.lo = N3.frac (140357636883) (549755813888) := by simp only [q11EdgeS005G008082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (140357636883 : Int) * 549755813888 = (140357636883 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P02LogValue.lo) = q11EdgeS005G008082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G008082P02.l.hi = N3.frac (280715273767) (1099511627776) := by simp only [q11EdgeS005G008082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (280715273767 : Int) * 1099511627776 = (280715273767 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P02LogValue.hi) = q11EdgeS005G008082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G008082P02.a.lo = N3.frac (264188420099) (549755813888) := by simp only [q11EdgeS005G008082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (264188420099 : Int) * 549755813888 = (264188420099 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G008082P02AtanValue.lo = q11EdgeS005G008082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G008082P02.a.hi = N3.frac (66047105025) (137438953472) := by simp only [q11EdgeS005G008082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (66047105025 : Int) * 137438953472 = (66047105025 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G008082P02AtanValue.hi = q11EdgeS005G008082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G008082P02_exact : edge (q11EdgeS005G008082X - pinnedEdge 2) q11EdgeS005G008082Y = q11EdgeS005G008082P02 := by
  rw [q11EdgeS005G008082P02U_exact]
  exact q11EdgeS005G008082P02AtU_exact

end Li2Lean.P0.Q11Data
end
