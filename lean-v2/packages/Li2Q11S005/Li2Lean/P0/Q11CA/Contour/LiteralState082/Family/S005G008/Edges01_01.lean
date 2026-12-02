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

def q11EdgeS005G008082P01U : Rat := ((924858344557657961783 : Rat) / 1281448315769882022500)
def q11EdgeS005G008082P01LogArgument : Rat := ((3006913340453455520787219987043969888539089 : Rat) / 1642109785989467266555552503568690506250000)
def q11EdgeS005G008082P01AtanArgument : Rat := ((924858344557657961783 : Rat) / 1466816410787500000000)
theorem q11EdgeS005G008082P01U_exact : q11EdgeS005G008082X - pinnedEdge 1 = q11EdgeS005G008082P01U := by
  have hBridge1 : q11EdgeS005G008082X = N3.frac (2810802925942727440441) (2562896631539764045000) := by simp only [q11EdgeS005G008082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1281448315769882022500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((2810802925942727440441 : Int) * 32 - (12 : Int) * 2562896631539764045000) * (1281448315769882022500 : Int) = (924858344557657961783 : Int) * 2562896631539764045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G008082X - pinnedEdge 1) = N3.frac (924858344557657961783) (1281448315769882022500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G008082P01U = N3.frac (924858344557657961783) (1281448315769882022500) := by simp only [q11EdgeS005G008082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1281448315769882022500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1281448315769882022500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (924858344557657961783 : Int) * 1281448315769882022500 = (924858344557657961783 : Int) * 1281448315769882022500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G008082X - pinnedEdge 1) = q11EdgeS005G008082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G008082P01LogArgument_exact : q11EdgeS005G008082P01U ^ 2 + q11EdgeS005G008082Y ^ 2 = q11EdgeS005G008082P01LogArgument := by
  have hBridge1 : q11EdgeS005G008082P01U = N3.frac (924858344557657961783) (1281448315769882022500) := by simp only [q11EdgeS005G008082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1281448315769882022500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1281448315769882022500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1642109785989467266555552503568690506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (924858344557657961783 : Int) * (924858344557657961783 : Int) * (1642109785989467266555552503568690506250000 : Int) = (855362957497931574417063737043969888539089 : Int) * 1281448315769882022500 * 1281448315769882022500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P01U * q11EdgeS005G008082P01U) = N3.frac (855362957497931574417063737043969888539089) (1642109785989467266555552503568690506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P01U ^ 2) = (q11EdgeS005G008082P01U * q11EdgeS005G008082P01U) := pow_two q11EdgeS005G008082P01U
  have hBridge8 : (q11EdgeS005G008082P01U ^ 2) = N3.frac (855362957497931574417063737043969888539089) (1642109785989467266555552503568690506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082Y = N3.frac (586726564315000000) (512579326307952809) := by simp only [q11EdgeS005G008082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (262737565758314762648888400570990481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (586726564315000000 : Int) * (586726564315000000 : Int) * (262737565758314762648888400570990481 : Int) = (344248061272883831419225000000000000 : Int) * 512579326307952809 * 512579326307952809 := by decide +kernel
  have hBridge14 : (q11EdgeS005G008082Y * q11EdgeS005G008082Y) = N3.frac (344248061272883831419225000000000000) (262737565758314762648888400570990481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G008082Y ^ 2) = (q11EdgeS005G008082Y * q11EdgeS005G008082Y) := pow_two q11EdgeS005G008082Y
  have hBridge16 : (q11EdgeS005G008082Y ^ 2) = N3.frac (344248061272883831419225000000000000) (262737565758314762648888400570990481) := hBridge15.trans hBridge14
  have hInt17 : (1642109785989467266555552503568690506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (262737565758314762648888400570990481 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1642109785989467266555552503568690506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((855362957497931574417063737043969888539089 : Int) * 262737565758314762648888400570990481 + (344248061272883831419225000000000000 : Int) * 1642109785989467266555552503568690506250000) * (1642109785989467266555552503568690506250000 : Int) = (3006913340453455520787219987043969888539089 : Int) * 1642109785989467266555552503568690506250000 * 262737565758314762648888400570990481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G008082P01U ^ 2) + (q11EdgeS005G008082Y ^ 2)) = N3.frac (3006913340453455520787219987043969888539089) (1642109785989467266555552503568690506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G008082P01LogArgument = N3.frac (3006913340453455520787219987043969888539089) (1642109785989467266555552503568690506250000) := by simp only [q11EdgeS005G008082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1642109785989467266555552503568690506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1642109785989467266555552503568690506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3006913340453455520787219987043969888539089 : Int) * 1642109785989467266555552503568690506250000 = (3006913340453455520787219987043969888539089 : Int) * 1642109785989467266555552503568690506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G008082P01U ^ 2) + (q11EdgeS005G008082Y ^ 2)) = q11EdgeS005G008082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G008082P01AtanArgument_exact : q11EdgeS005G008082P01U / q11EdgeS005G008082Y = q11EdgeS005G008082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G008082P01U = N3.frac (924858344557657961783) (1281448315769882022500) := by simp only [q11EdgeS005G008082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082Y = N3.frac (586726564315000000) (512579326307952809) := by simp only [q11EdgeS005G008082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1281448315769882022500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1466816410787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (586726564315000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (924858344557657961783 : Int) * 512579326307952809 * (1466816410787500000000 : Int) = (924858344557657961783 : Int) * 1281448315769882022500 * (586726564315000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P01U / q11EdgeS005G008082Y) = N3.frac (924858344557657961783) (1466816410787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G008082P01AtanArgument = N3.frac (924858344557657961783) (1466816410787500000000) := by simp only [q11EdgeS005G008082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1466816410787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1466816410787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (924858344557657961783 : Int) * 1466816410787500000000 = (924858344557657961783 : Int) * 1466816410787500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G008082P01U / q11EdgeS005G008082Y) = q11EdgeS005G008082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G008082P01LogK : Int := 1
def q11EdgeS005G008082P01LogDown : Rat := ((1006673308249 : Rat) / 1099511627776)
def q11EdgeS005G008082P01LogUp : Rat := ((503336654125 : Rat) / 549755813888)
def q11EdgeS005G008082P01LogY : Rat := ((-92838319527 : Rat) / 2106184936025)
theorem q11EdgeS005G008082P01LogK_exact : logRed q11EdgeS005G008082P01LogArgument = q11EdgeS005G008082P01LogK := by
  have hBridge1 : q11EdgeS005G008082P01LogArgument = N3.frac (3006913340453455520787219987043969888539089) (1642109785989467266555552503568690506250000) := by simp only [q11EdgeS005G008082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1642109785989467266555552503568690506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (341245634949989166208750211008399328243809 : Int) * 3006913340453455520787219987043969888539089 + (-624864464518338790707907158675688911452083 : Int) * 1642109785989467266555552503568690506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G008082P01LogArgument.num = (3006913340453455520787219987043969888539089 : Int) ∧ q11EdgeS005G008082P01LogArgument.den = (1642109785989467266555552503568690506250000 : Nat) := N3.canonical hInt2 (341245634949989166208750211008399328243809) (-624864464518338790707907158675688911452083) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3006913340453455520787219987043969888539089 := by decide +kernel
  have hInt6 : (3006913340453455520787219987043969888539089 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 3006913340453455520787219987043969888539089 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1642109785989467266555552503568690506250000 := by decide +kernel
  have hInt9 : (1642109785989467266555552503568690506250000 : Nat) < 2 ^ (140 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1642109785989467266555552503568690506250000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1642109785989467266555552503568690506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3284219571978934533111105007137381012500000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3006913340453455520787219987043969888539089 : Int) * 1 * (3284219571978934533111105007137381012500000 : Int) = (3006913340453455520787219987043969888539089 : Int) * 1642109785989467266555552503568690506250000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082P01LogArgument / pow2z (1 : Int)) = N3.frac (3006913340453455520787219987043969888539089) (3284219571978934533111105007137381012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3284219571978934533111105007137381012500000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (3006913340453455520787219987043969888539089 : Int) * 3 ≤ (4 : Int) * 3284219571978934533111105007137381012500000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G008082P01LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (3284219571978934533111105007137381012500000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 3284219571978934533111105007137381012500000 ≤ (3006913340453455520787219987043969888539089 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G008082P01LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G008082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G008082P01LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3006913340453455520787219987043969888539089 : Int) - (Nat.log2 1642109785989467266555552503568690506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G008082P01LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G008082P01LogDown_exact : rdn (q11EdgeS005G008082P01LogArgument / pow2z q11EdgeS005G008082P01LogK) = q11EdgeS005G008082P01LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G008082P01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G008082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G008082P01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P01LogArgument = N3.frac (3006913340453455520787219987043969888539089) (1642109785989467266555552503568690506250000) := by simp only [q11EdgeS005G008082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1642109785989467266555552503568690506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3284219571978934533111105007137381012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3006913340453455520787219987043969888539089 : Int) * 1 * (3284219571978934533111105007137381012500000 : Int) = (3006913340453455520787219987043969888539089 : Int) * 1642109785989467266555552503568690506250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P01LogArgument / pow2z q11EdgeS005G008082P01LogK) = N3.frac (3006913340453455520787219987043969888539089) (3284219571978934533111105007137381012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3284219571978934533111105007137381012500000 : Nat) := by decide +kernel
  have hInt17 : (1006673308249 : Int) * 3284219571978934533111105007137381012500000 ≤ (3006913340453455520787219987043969888539089 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3006913340453455520787219987043969888539089 : Int) * 1099511627776 < ((1006673308249 : Int)+1) * 3284219571978934533111105007137381012500000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G008082P01LogArgument / pow2z q11EdgeS005G008082P01LogK)) = N3.frac (1006673308249) 1099511627776 := root129_rdn_cert (1006673308249 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G008082P01LogDown = N3.frac (1006673308249) (1099511627776) := by simp only [q11EdgeS005G008082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1006673308249 : Int) * 1099511627776 = (1006673308249 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G008082P01LogArgument / pow2z q11EdgeS005G008082P01LogK)) = q11EdgeS005G008082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G008082P01LogUp_exact : rup (q11EdgeS005G008082P01LogArgument / pow2z q11EdgeS005G008082P01LogK) = q11EdgeS005G008082P01LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G008082P01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G008082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G008082P01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P01LogArgument = N3.frac (3006913340453455520787219987043969888539089) (1642109785989467266555552503568690506250000) := by simp only [q11EdgeS005G008082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1642109785989467266555552503568690506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3284219571978934533111105007137381012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3006913340453455520787219987043969888539089 : Int) * 1 * (3284219571978934533111105007137381012500000 : Int) = (3006913340453455520787219987043969888539089 : Int) * 1642109785989467266555552503568690506250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P01LogArgument / pow2z q11EdgeS005G008082P01LogK) = N3.frac (3006913340453455520787219987043969888539089) (3284219571978934533111105007137381012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3284219571978934533111105007137381012500000 : Nat) := by decide +kernel
  have hInt17 : ((1006673308250 : Int)-1) * 3284219571978934533111105007137381012500000 < (3006913340453455520787219987043969888539089 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3006913340453455520787219987043969888539089 : Int) * 1099511627776 ≤ (1006673308250 : Int) * 3284219571978934533111105007137381012500000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G008082P01LogArgument / pow2z q11EdgeS005G008082P01LogK)) = N3.frac (1006673308250) 1099511627776 := root129_rup_cert (1006673308250 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G008082P01LogUp = N3.frac (503336654125) (549755813888) := by simp only [q11EdgeS005G008082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1006673308250 : Int) * 549755813888 = (503336654125 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G008082P01LogArgument / pow2z q11EdgeS005G008082P01LogK)) = q11EdgeS005G008082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G008082P01LogY_exact : logCoordinate q11EdgeS005G008082P01LogDown = q11EdgeS005G008082P01LogY := by
  have hBridge1 : q11EdgeS005G008082P01LogDown = N3.frac (1006673308249) (1099511627776) := by simp only [q11EdgeS005G008082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1006673308249 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-92838319527 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G008082P01LogDown - (1 : Rat)) = N3.frac (-92838319527) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1006673308249 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2106184936025 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G008082P01LogDown + (1 : Rat)) = N3.frac (2106184936025) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2106184936025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2106184936025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-92838319527 : Int) * 1099511627776 * (2106184936025 : Int) = (-92838319527 : Int) * 1099511627776 * (2106184936025 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G008082P01LogDown - (1 : Rat)) / (q11EdgeS005G008082P01LogDown + (1 : Rat))) = N3.frac (-92838319527) (2106184936025) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G008082P01LogDown = ((q11EdgeS005G008082P01LogDown - (1 : Rat)) / (q11EdgeS005G008082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G008082P01LogDown = N3.frac (-92838319527) (2106184936025) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G008082P01LogY = N3.frac (-92838319527) (2106184936025) := by simp only [q11EdgeS005G008082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2106184936025 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2106184936025 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-92838319527 : Int) * 2106184936025 = (-92838319527 : Int) * 2106184936025 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G008082P01LogDown = q11EdgeS005G008082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G008082P01LogH0 : Rat := ((132354056237230629836718555979720482188280671702540468838029572204914232453317135688090289693083275985958515155580846293000668 : Rat) / 132268292692011549100077568557179362746149575883085271537250055597321800229539616925633098592793720221227761542987823486328125)
def q11EdgeS005G008082P01LogH1 : Rat := ((29851725443243900159157994047421569581527970630541404066965013214867362602083795222543687660928029101 : Rat) / 89450752407549428384305344065888013353567502299360590274007241271833621864897876694729332122802734375)
def q11EdgeS005G008082P01LogH2 : Rat := ((1346179431473136050116627387339214986276900241977611795291363538955153422048 : Rat) / 6721554722372051023118332428464839158525204639410943405265293941737548828125)
def q11EdgeS005G008082P01LogH3 : Rat := ((216788149859214394109996703287466626176266383008087 : Rat) / 1515223628751578700511229077345465571470924530078125)
def q11EdgeS005G008082P01LogH4 : Rat := ((48873735414278342916340436 : Rat) / 439165483489124700937261875)
def q11EdgeS005G008082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G008082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G008082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G008082P01LogP1 : Rat := ((8618953572597349503729 : Rat) / 4436014984738633342800625)
def q11EdgeS005G008082P01LogP2 : Rat := ((74286360686588614462151810169581282584905441 : Rat) / 19678228944825697409236741264226825603518500390625)
def q11EdgeS005G008082P01LogP3 : Rat := ((640270693834928231803061407622326617337770538473005827487741889489 : Rat) / 87292918472364299001536784785257651409418242070271992276172648593994140625)
def q11EdgeS005G008082P01LogP4 : Rat := ((5518463384057938443077156998875690232160163495815341520726415877137973409225098911404481 : Rat) / 387232694404975880451538285999515209322803040256972252268429615895383644436787344998828277587890625)
def q11EdgeS005G008082P01LogP5 : Rat := ((47563379699273827762729648446219400959376963009504851312333650184646421744070918667364374116934536863736809649 : Rat) / 1717770034961188949351656734508822892807137349130977552431818903861322080903111908125105176529788574301659240818023681640625)
def q11EdgeS005G008082P01LogP6 : Rat := ((409946561383860404860726686221591733656266097334619203512529915156197176562744143513558050034828503099035591002466255568299888681121 : Rat) / 7620053615422840260865295827699533082316415857757425751350543381330963735949854719731628827583604600038517757479829327515523778610289096832275390625)
theorem q11EdgeS005G008082P01LogH6_exact : hsum (q11EdgeS005G008082P01LogY ^ 2) 6 0 = q11EdgeS005G008082P01LogH6 := by
  have hBridge1 : q11EdgeS005G008082P01LogY = N3.frac (-92838319527) (2106184936025) := by simp only [q11EdgeS005G008082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106184936025 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106184936025 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4436014984738633342800625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92838319527 : Int) * (-92838319527 : Int) * (4436014984738633342800625 : Int) = (8618953572597349503729 : Int) * 2106184936025 * 2106184936025 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogY) = N3.frac (8618953572597349503729) (4436014984738633342800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P01LogY ^ 2) = (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogY) := pow_two q11EdgeS005G008082P01LogY
  have hBridge8 : (q11EdgeS005G008082P01LogY ^ 2) = N3.frac (8618953572597349503729) (4436014984738633342800625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G008082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G008082P01LogH5_exact : hsum (q11EdgeS005G008082P01LogY ^ 2) 5 1 = q11EdgeS005G008082P01LogH5 := by
  have hBridge1 : q11EdgeS005G008082P01LogY = N3.frac (-92838319527) (2106184936025) := by simp only [q11EdgeS005G008082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106184936025 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106184936025 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4436014984738633342800625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92838319527 : Int) * (-92838319527 : Int) * (4436014984738633342800625 : Int) = (8618953572597349503729 : Int) * 2106184936025 * 2106184936025 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogY) = N3.frac (8618953572597349503729) (4436014984738633342800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P01LogY ^ 2) = (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogY) := pow_two q11EdgeS005G008082P01LogY
  have hBridge8 : (q11EdgeS005G008082P01LogY ^ 2) = N3.frac (8618953572597349503729) (4436014984738633342800625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4436014984738633342800625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8618953572597349503729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4436014984738633342800625 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P01LogY ^ 2) * q11EdgeS005G008082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G008082P01LogY ^ 2) * q11EdgeS005G008082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G008082P01LogY ^ 2) * q11EdgeS005G008082P01LogH6)) = q11EdgeS005G008082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P01LogY ^ 2) 5 0 q11EdgeS005G008082P01LogH6 q11EdgeS005G008082P01LogH5 q11EdgeS005G008082P01LogH6_exact hBridge32
theorem q11EdgeS005G008082P01LogH4_exact : hsum (q11EdgeS005G008082P01LogY ^ 2) 4 2 = q11EdgeS005G008082P01LogH4 := by
  have hBridge1 : q11EdgeS005G008082P01LogY = N3.frac (-92838319527) (2106184936025) := by simp only [q11EdgeS005G008082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106184936025 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106184936025 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4436014984738633342800625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92838319527 : Int) * (-92838319527 : Int) * (4436014984738633342800625 : Int) = (8618953572597349503729 : Int) * 2106184936025 * 2106184936025 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogY) = N3.frac (8618953572597349503729) (4436014984738633342800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P01LogY ^ 2) = (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogY) := pow_two q11EdgeS005G008082P01LogY
  have hBridge8 : (q11EdgeS005G008082P01LogY ^ 2) = N3.frac (8618953572597349503729) (4436014984738633342800625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P01LogH4 = N3.frac (48873735414278342916340436) (439165483489124700937261875) := by simp only [q11EdgeS005G008082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4436014984738633342800625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (48796164832124966770806875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8618953572597349503729 : Int) * (1 : Int) * (48796164832124966770806875 : Int) = (8618953572597349503729 : Int) * 4436014984738633342800625 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P01LogY ^ 2) * q11EdgeS005G008082P01LogH5) = N3.frac (8618953572597349503729) (48796164832124966770806875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (48796164832124966770806875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (439165483489124700937261875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 48796164832124966770806875 + (8618953572597349503729 : Int) * 9) * (439165483489124700937261875 : Int) = (48873735414278342916340436 : Int) * 9 * 48796164832124966770806875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G008082P01LogY ^ 2) * q11EdgeS005G008082P01LogH5)) = N3.frac (48873735414278342916340436) (439165483489124700937261875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (439165483489124700937261875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (439165483489124700937261875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (48873735414278342916340436 : Int) * 439165483489124700937261875 = (48873735414278342916340436 : Int) * 439165483489124700937261875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G008082P01LogY ^ 2) * q11EdgeS005G008082P01LogH5)) = q11EdgeS005G008082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P01LogY ^ 2) 4 1 q11EdgeS005G008082P01LogH5 q11EdgeS005G008082P01LogH4 q11EdgeS005G008082P01LogH5_exact hBridge32
theorem q11EdgeS005G008082P01LogH3_exact : hsum (q11EdgeS005G008082P01LogY ^ 2) 3 3 = q11EdgeS005G008082P01LogH3 := by
  have hBridge1 : q11EdgeS005G008082P01LogY = N3.frac (-92838319527) (2106184936025) := by simp only [q11EdgeS005G008082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106184936025 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106184936025 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4436014984738633342800625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92838319527 : Int) * (-92838319527 : Int) * (4436014984738633342800625 : Int) = (8618953572597349503729 : Int) * 2106184936025 * 2106184936025 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogY) = N3.frac (8618953572597349503729) (4436014984738633342800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P01LogY ^ 2) = (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogY) := pow_two q11EdgeS005G008082P01LogY
  have hBridge8 : (q11EdgeS005G008082P01LogY ^ 2) = N3.frac (8618953572597349503729) (4436014984738633342800625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P01LogH3 = N3.frac (216788149859214394109996703287466626176266383008087) (1515223628751578700511229077345465571470924530078125) := by simp only [q11EdgeS005G008082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P01LogH4 = N3.frac (48873735414278342916340436) (439165483489124700937261875) := by simp only [q11EdgeS005G008082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4436014984738633342800625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (439165483489124700937261875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (216460518393082671501604153906495081638703504296875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8618953572597349503729 : Int) * (48873735414278342916340436 : Int) * (216460518393082671501604153906495081638703504296875 : Int) = (46804495161674658341792768710220648223268387316 : Int) * 4436014984738633342800625 * 439165483489124700937261875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P01LogY ^ 2) * q11EdgeS005G008082P01LogH4) = N3.frac (46804495161674658341792768710220648223268387316) (216460518393082671501604153906495081638703504296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (216460518393082671501604153906495081638703504296875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1515223628751578700511229077345465571470924530078125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 216460518393082671501604153906495081638703504296875 + (46804495161674658341792768710220648223268387316 : Int) * 7) * (1515223628751578700511229077345465571470924530078125 : Int) = (216788149859214394109996703287466626176266383008087 : Int) * 7 * 216460518393082671501604153906495081638703504296875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G008082P01LogY ^ 2) * q11EdgeS005G008082P01LogH4)) = N3.frac (216788149859214394109996703287466626176266383008087) (1515223628751578700511229077345465571470924530078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1515223628751578700511229077345465571470924530078125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1515223628751578700511229077345465571470924530078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (216788149859214394109996703287466626176266383008087 : Int) * 1515223628751578700511229077345465571470924530078125 = (216788149859214394109996703287466626176266383008087 : Int) * 1515223628751578700511229077345465571470924530078125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G008082P01LogY ^ 2) * q11EdgeS005G008082P01LogH4)) = q11EdgeS005G008082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P01LogY ^ 2) 3 2 q11EdgeS005G008082P01LogH4 q11EdgeS005G008082P01LogH3 q11EdgeS005G008082P01LogH4_exact hBridge32
theorem q11EdgeS005G008082P01LogH2_exact : hsum (q11EdgeS005G008082P01LogY ^ 2) 2 4 = q11EdgeS005G008082P01LogH2 := by
  have hBridge1 : q11EdgeS005G008082P01LogY = N3.frac (-92838319527) (2106184936025) := by simp only [q11EdgeS005G008082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106184936025 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106184936025 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4436014984738633342800625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92838319527 : Int) * (-92838319527 : Int) * (4436014984738633342800625 : Int) = (8618953572597349503729 : Int) * 2106184936025 * 2106184936025 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogY) = N3.frac (8618953572597349503729) (4436014984738633342800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P01LogY ^ 2) = (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogY) := pow_two q11EdgeS005G008082P01LogY
  have hBridge8 : (q11EdgeS005G008082P01LogY ^ 2) = N3.frac (8618953572597349503729) (4436014984738633342800625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P01LogH2 = N3.frac (1346179431473136050116627387339214986276900241977611795291363538955153422048) (6721554722372051023118332428464839158525204639410943405265293941737548828125) := by simp only [q11EdgeS005G008082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P01LogH3 = N3.frac (216788149859214394109996703287466626176266383008087) (1515223628751578700511229077345465571470924530078125) := by simp only [q11EdgeS005G008082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4436014984738633342800625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1515223628751578700511229077345465571470924530078125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6721554722372051023118332428464839158525204639410943405265293941737548828125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8618953572597349503729 : Int) * (216788149859214394109996703287466626176266383008087 : Int) * (6721554722372051023118332428464839158525204639410943405265293941737548828125 : Int) = (1868486998725845492960901646247154571859314095423114238304750607643656423 : Int) * 4436014984738633342800625 * 1515223628751578700511229077345465571470924530078125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P01LogY ^ 2) * q11EdgeS005G008082P01LogH3) = N3.frac (1868486998725845492960901646247154571859314095423114238304750607643656423) (6721554722372051023118332428464839158525204639410943405265293941737548828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6721554722372051023118332428464839158525204639410943405265293941737548828125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6721554722372051023118332428464839158525204639410943405265293941737548828125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6721554722372051023118332428464839158525204639410943405265293941737548828125 + (1868486998725845492960901646247154571859314095423114238304750607643656423 : Int) * 5) * (6721554722372051023118332428464839158525204639410943405265293941737548828125 : Int) = (1346179431473136050116627387339214986276900241977611795291363538955153422048 : Int) * 5 * 6721554722372051023118332428464839158525204639410943405265293941737548828125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G008082P01LogY ^ 2) * q11EdgeS005G008082P01LogH3)) = N3.frac (1346179431473136050116627387339214986276900241977611795291363538955153422048) (6721554722372051023118332428464839158525204639410943405265293941737548828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6721554722372051023118332428464839158525204639410943405265293941737548828125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6721554722372051023118332428464839158525204639410943405265293941737548828125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1346179431473136050116627387339214986276900241977611795291363538955153422048 : Int) * 6721554722372051023118332428464839158525204639410943405265293941737548828125 = (1346179431473136050116627387339214986276900241977611795291363538955153422048 : Int) * 6721554722372051023118332428464839158525204639410943405265293941737548828125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G008082P01LogY ^ 2) * q11EdgeS005G008082P01LogH3)) = q11EdgeS005G008082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P01LogY ^ 2) 2 3 q11EdgeS005G008082P01LogH3 q11EdgeS005G008082P01LogH2 q11EdgeS005G008082P01LogH3_exact hBridge32
theorem q11EdgeS005G008082P01LogH1_exact : hsum (q11EdgeS005G008082P01LogY ^ 2) 1 5 = q11EdgeS005G008082P01LogH1 := by
  have hBridge1 : q11EdgeS005G008082P01LogY = N3.frac (-92838319527) (2106184936025) := by simp only [q11EdgeS005G008082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106184936025 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106184936025 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4436014984738633342800625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92838319527 : Int) * (-92838319527 : Int) * (4436014984738633342800625 : Int) = (8618953572597349503729 : Int) * 2106184936025 * 2106184936025 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogY) = N3.frac (8618953572597349503729) (4436014984738633342800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P01LogY ^ 2) = (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogY) := pow_two q11EdgeS005G008082P01LogY
  have hBridge8 : (q11EdgeS005G008082P01LogY ^ 2) = N3.frac (8618953572597349503729) (4436014984738633342800625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P01LogH1 = N3.frac (29851725443243900159157994047421569581527970630541404066965013214867362602083795222543687660928029101) (89450752407549428384305344065888013353567502299360590274007241271833621864897876694729332122802734375) := by simp only [q11EdgeS005G008082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P01LogH2 = N3.frac (1346179431473136050116627387339214986276900241977611795291363538955153422048) (6721554722372051023118332428464839158525204639410943405265293941737548828125) := by simp only [q11EdgeS005G008082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4436014984738633342800625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6721554722372051023118332428464839158525204639410943405265293941737548828125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (29816917469183142794768448021962671117855834099786863424669080423944540621632625564909777374267578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8618953572597349503729 : Int) * (1346179431473136050116627387339214986276900241977611795291363538955153422048 : Int) * (29816917469183142794768448021962671117855834099786863424669080423944540621632625564909777374267578125 : Int) = (11602658020252454796515341819632821224045510251513547431977596974273993483723219211303428886816992 : Int) * 4436014984738633342800625 * 6721554722372051023118332428464839158525204639410943405265293941737548828125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P01LogY ^ 2) * q11EdgeS005G008082P01LogH2) = N3.frac (11602658020252454796515341819632821224045510251513547431977596974273993483723219211303428886816992) (29816917469183142794768448021962671117855834099786863424669080423944540621632625564909777374267578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (29816917469183142794768448021962671117855834099786863424669080423944540621632625564909777374267578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (89450752407549428384305344065888013353567502299360590274007241271833621864897876694729332122802734375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 29816917469183142794768448021962671117855834099786863424669080423944540621632625564909777374267578125 + (11602658020252454796515341819632821224045510251513547431977596974273993483723219211303428886816992 : Int) * 3) * (89450752407549428384305344065888013353567502299360590274007241271833621864897876694729332122802734375 : Int) = (29851725443243900159157994047421569581527970630541404066965013214867362602083795222543687660928029101 : Int) * 3 * 29816917469183142794768448021962671117855834099786863424669080423944540621632625564909777374267578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G008082P01LogY ^ 2) * q11EdgeS005G008082P01LogH2)) = N3.frac (29851725443243900159157994047421569581527970630541404066965013214867362602083795222543687660928029101) (89450752407549428384305344065888013353567502299360590274007241271833621864897876694729332122802734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89450752407549428384305344065888013353567502299360590274007241271833621864897876694729332122802734375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (89450752407549428384305344065888013353567502299360590274007241271833621864897876694729332122802734375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (29851725443243900159157994047421569581527970630541404066965013214867362602083795222543687660928029101 : Int) * 89450752407549428384305344065888013353567502299360590274007241271833621864897876694729332122802734375 = (29851725443243900159157994047421569581527970630541404066965013214867362602083795222543687660928029101 : Int) * 89450752407549428384305344065888013353567502299360590274007241271833621864897876694729332122802734375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G008082P01LogY ^ 2) * q11EdgeS005G008082P01LogH2)) = q11EdgeS005G008082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P01LogY ^ 2) 1 4 q11EdgeS005G008082P01LogH2 q11EdgeS005G008082P01LogH1 q11EdgeS005G008082P01LogH2_exact hBridge32
theorem q11EdgeS005G008082P01LogH0_exact : hsum (q11EdgeS005G008082P01LogY ^ 2) 0 6 = q11EdgeS005G008082P01LogH0 := by
  have hBridge1 : q11EdgeS005G008082P01LogY = N3.frac (-92838319527) (2106184936025) := by simp only [q11EdgeS005G008082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2106184936025 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2106184936025 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4436014984738633342800625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-92838319527 : Int) * (-92838319527 : Int) * (4436014984738633342800625 : Int) = (8618953572597349503729 : Int) * 2106184936025 * 2106184936025 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogY) = N3.frac (8618953572597349503729) (4436014984738633342800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P01LogY ^ 2) = (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogY) := pow_two q11EdgeS005G008082P01LogY
  have hBridge8 : (q11EdgeS005G008082P01LogY ^ 2) = N3.frac (8618953572597349503729) (4436014984738633342800625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P01LogH0 = N3.frac (132354056237230629836718555979720482188280671702540468838029572204914232453317135688090289693083275985958515155580846293000668) (132268292692011549100077568557179362746149575883085271537250055597321800229539616925633098592793720221227761542987823486328125) := by simp only [q11EdgeS005G008082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P01LogH1 = N3.frac (29851725443243900159157994047421569581527970630541404066965013214867362602083795222543687660928029101) (89450752407549428384305344065888013353567502299360590274007241271833621864897876694729332122802734375) := by simp only [q11EdgeS005G008082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4436014984738633342800625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (89450752407549428384305344065888013353567502299360590274007241271833621864897876694729332122802734375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (132268292692011549100077568557179362746149575883085271537250055597321800229539616925633098592793720221227761542987823486328125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8618953572597349503729 : Int) * (29851725443243900159157994047421569581527970630541404066965013214867362602083795222543687660928029101 : Int) * (132268292692011549100077568557179362746149575883085271537250055597321800229539616925633098592793720221227761542987823486328125 : Int) = (85763545219080736640987422541119442131095819455197300779516607592432223777518762457191100289555764730753612593022806672543 : Int) * 4436014984738633342800625 * 89450752407549428384305344065888013353567502299360590274007241271833621864897876694729332122802734375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P01LogY ^ 2) * q11EdgeS005G008082P01LogH1) = N3.frac (85763545219080736640987422541119442131095819455197300779516607592432223777518762457191100289555764730753612593022806672543) (132268292692011549100077568557179362746149575883085271537250055597321800229539616925633098592793720221227761542987823486328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (132268292692011549100077568557179362746149575883085271537250055597321800229539616925633098592793720221227761542987823486328125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (132268292692011549100077568557179362746149575883085271537250055597321800229539616925633098592793720221227761542987823486328125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 132268292692011549100077568557179362746149575883085271537250055597321800229539616925633098592793720221227761542987823486328125 + (85763545219080736640987422541119442131095819455197300779516607592432223777518762457191100289555764730753612593022806672543 : Int) * 1) * (132268292692011549100077568557179362746149575883085271537250055597321800229539616925633098592793720221227761542987823486328125 : Int) = (132354056237230629836718555979720482188280671702540468838029572204914232453317135688090289693083275985958515155580846293000668 : Int) * 1 * 132268292692011549100077568557179362746149575883085271537250055597321800229539616925633098592793720221227761542987823486328125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G008082P01LogY ^ 2) * q11EdgeS005G008082P01LogH1)) = N3.frac (132354056237230629836718555979720482188280671702540468838029572204914232453317135688090289693083275985958515155580846293000668) (132268292692011549100077568557179362746149575883085271537250055597321800229539616925633098592793720221227761542987823486328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (132268292692011549100077568557179362746149575883085271537250055597321800229539616925633098592793720221227761542987823486328125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (132268292692011549100077568557179362746149575883085271537250055597321800229539616925633098592793720221227761542987823486328125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (132354056237230629836718555979720482188280671702540468838029572204914232453317135688090289693083275985958515155580846293000668 : Int) * 132268292692011549100077568557179362746149575883085271537250055597321800229539616925633098592793720221227761542987823486328125 = (132354056237230629836718555979720482188280671702540468838029572204914232453317135688090289693083275985958515155580846293000668 : Int) * 132268292692011549100077568557179362746149575883085271537250055597321800229539616925633098592793720221227761542987823486328125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G008082P01LogY ^ 2) * q11EdgeS005G008082P01LogH1)) = q11EdgeS005G008082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P01LogY ^ 2) 0 5 q11EdgeS005G008082P01LogH1 q11EdgeS005G008082P01LogH0 q11EdgeS005G008082P01LogH1_exact hBridge32
theorem q11EdgeS005G008082P01LogP0_exact : (q11EdgeS005G008082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G008082P01LogP0 := by
  have hBridge1 : q11EdgeS005G008082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G008082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G008082P01LogP1_exact : (q11EdgeS005G008082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G008082P01LogP1 := by
  have hBridge1 : q11EdgeS005G008082P01LogP1 = N3.frac (8618953572597349503729) (4436014984738633342800625) := by simp only [q11EdgeS005G008082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P01LogY = N3.frac (-92838319527) (2106184936025) := by simp only [q11EdgeS005G008082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2106184936025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2106184936025 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4436014984738633342800625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92838319527 : Int) * (-92838319527 : Int) * (4436014984738633342800625 : Int) = (8618953572597349503729 : Int) * 2106184936025 * 2106184936025 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogY) = N3.frac (8618953572597349503729) (4436014984738633342800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P01LogY ^ 2) = (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogY) := pow_two q11EdgeS005G008082P01LogY
  have hBridge10 : (q11EdgeS005G008082P01LogY ^ 2) = N3.frac (8618953572597349503729) (4436014984738633342800625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4436014984738633342800625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4436014984738633342800625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (8618953572597349503729 : Int) * (4436014984738633342800625 : Int) = (8618953572597349503729 : Int) * 1 * 4436014984738633342800625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P01LogP0 * (q11EdgeS005G008082P01LogY ^ 2)) = N3.frac (8618953572597349503729) (4436014984738633342800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4436014984738633342800625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4436014984738633342800625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8618953572597349503729 : Int) * 4436014984738633342800625 = (8618953572597349503729 : Int) * 4436014984738633342800625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P01LogP0 * (q11EdgeS005G008082P01LogY ^ 2)) = q11EdgeS005G008082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P01LogY ^ 2) 0 q11EdgeS005G008082P01LogP0 q11EdgeS005G008082P01LogP1 q11EdgeS005G008082P01LogP0_exact hBridge19
theorem q11EdgeS005G008082P01LogP2_exact : (q11EdgeS005G008082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G008082P01LogP2 := by
  have hBridge1 : q11EdgeS005G008082P01LogP2 = N3.frac (74286360686588614462151810169581282584905441) (19678228944825697409236741264226825603518500390625) := by simp only [q11EdgeS005G008082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P01LogP1 = N3.frac (8618953572597349503729) (4436014984738633342800625) := by simp only [q11EdgeS005G008082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P01LogY = N3.frac (-92838319527) (2106184936025) := by simp only [q11EdgeS005G008082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2106184936025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2106184936025 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4436014984738633342800625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92838319527 : Int) * (-92838319527 : Int) * (4436014984738633342800625 : Int) = (8618953572597349503729 : Int) * 2106184936025 * 2106184936025 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogY) = N3.frac (8618953572597349503729) (4436014984738633342800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P01LogY ^ 2) = (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogY) := pow_two q11EdgeS005G008082P01LogY
  have hBridge10 : (q11EdgeS005G008082P01LogY ^ 2) = N3.frac (8618953572597349503729) (4436014984738633342800625) := hBridge9.trans hBridge8
  have hInt11 : (4436014984738633342800625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4436014984738633342800625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (19678228944825697409236741264226825603518500390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8618953572597349503729 : Int) * (8618953572597349503729 : Int) * (19678228944825697409236741264226825603518500390625 : Int) = (74286360686588614462151810169581282584905441 : Int) * 4436014984738633342800625 * 4436014984738633342800625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P01LogP1 * (q11EdgeS005G008082P01LogY ^ 2)) = N3.frac (74286360686588614462151810169581282584905441) (19678228944825697409236741264226825603518500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19678228944825697409236741264226825603518500390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (19678228944825697409236741264226825603518500390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (74286360686588614462151810169581282584905441 : Int) * 19678228944825697409236741264226825603518500390625 = (74286360686588614462151810169581282584905441 : Int) * 19678228944825697409236741264226825603518500390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P01LogP1 * (q11EdgeS005G008082P01LogY ^ 2)) = q11EdgeS005G008082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P01LogY ^ 2) 1 q11EdgeS005G008082P01LogP1 q11EdgeS005G008082P01LogP2 q11EdgeS005G008082P01LogP1_exact hBridge19
theorem q11EdgeS005G008082P01LogP3_exact : (q11EdgeS005G008082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G008082P01LogP3 := by
  have hBridge1 : q11EdgeS005G008082P01LogP3 = N3.frac (640270693834928231803061407622326617337770538473005827487741889489) (87292918472364299001536784785257651409418242070271992276172648593994140625) := by simp only [q11EdgeS005G008082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P01LogP2 = N3.frac (74286360686588614462151810169581282584905441) (19678228944825697409236741264226825603518500390625) := by simp only [q11EdgeS005G008082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P01LogY = N3.frac (-92838319527) (2106184936025) := by simp only [q11EdgeS005G008082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2106184936025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2106184936025 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4436014984738633342800625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92838319527 : Int) * (-92838319527 : Int) * (4436014984738633342800625 : Int) = (8618953572597349503729 : Int) * 2106184936025 * 2106184936025 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogY) = N3.frac (8618953572597349503729) (4436014984738633342800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P01LogY ^ 2) = (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogY) := pow_two q11EdgeS005G008082P01LogY
  have hBridge10 : (q11EdgeS005G008082P01LogY ^ 2) = N3.frac (8618953572597349503729) (4436014984738633342800625) := hBridge9.trans hBridge8
  have hInt11 : (19678228944825697409236741264226825603518500390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4436014984738633342800625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (87292918472364299001536784785257651409418242070271992276172648593994140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (74286360686588614462151810169581282584905441 : Int) * (8618953572597349503729 : Int) * (87292918472364299001536784785257651409418242070271992276172648593994140625 : Int) = (640270693834928231803061407622326617337770538473005827487741889489 : Int) * 19678228944825697409236741264226825603518500390625 * 4436014984738633342800625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P01LogP2 * (q11EdgeS005G008082P01LogY ^ 2)) = N3.frac (640270693834928231803061407622326617337770538473005827487741889489) (87292918472364299001536784785257651409418242070271992276172648593994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (87292918472364299001536784785257651409418242070271992276172648593994140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (87292918472364299001536784785257651409418242070271992276172648593994140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (640270693834928231803061407622326617337770538473005827487741889489 : Int) * 87292918472364299001536784785257651409418242070271992276172648593994140625 = (640270693834928231803061407622326617337770538473005827487741889489 : Int) * 87292918472364299001536784785257651409418242070271992276172648593994140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P01LogP2 * (q11EdgeS005G008082P01LogY ^ 2)) = q11EdgeS005G008082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P01LogY ^ 2) 2 q11EdgeS005G008082P01LogP2 q11EdgeS005G008082P01LogP3 q11EdgeS005G008082P01LogP2_exact hBridge19
theorem q11EdgeS005G008082P01LogP4_exact : (q11EdgeS005G008082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G008082P01LogP4 := by
  have hBridge1 : q11EdgeS005G008082P01LogP4 = N3.frac (5518463384057938443077156998875690232160163495815341520726415877137973409225098911404481) (387232694404975880451538285999515209322803040256972252268429615895383644436787344998828277587890625) := by simp only [q11EdgeS005G008082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P01LogP3 = N3.frac (640270693834928231803061407622326617337770538473005827487741889489) (87292918472364299001536784785257651409418242070271992276172648593994140625) := by simp only [q11EdgeS005G008082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P01LogY = N3.frac (-92838319527) (2106184936025) := by simp only [q11EdgeS005G008082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2106184936025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2106184936025 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4436014984738633342800625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92838319527 : Int) * (-92838319527 : Int) * (4436014984738633342800625 : Int) = (8618953572597349503729 : Int) * 2106184936025 * 2106184936025 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogY) = N3.frac (8618953572597349503729) (4436014984738633342800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P01LogY ^ 2) = (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogY) := pow_two q11EdgeS005G008082P01LogY
  have hBridge10 : (q11EdgeS005G008082P01LogY ^ 2) = N3.frac (8618953572597349503729) (4436014984738633342800625) := hBridge9.trans hBridge8
  have hInt11 : (87292918472364299001536784785257651409418242070271992276172648593994140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4436014984738633342800625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (387232694404975880451538285999515209322803040256972252268429615895383644436787344998828277587890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (640270693834928231803061407622326617337770538473005827487741889489 : Int) * (8618953572597349503729 : Int) * (387232694404975880451538285999515209322803040256972252268429615895383644436787344998828277587890625 : Int) = (5518463384057938443077156998875690232160163495815341520726415877137973409225098911404481 : Int) * 87292918472364299001536784785257651409418242070271992276172648593994140625 * 4436014984738633342800625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P01LogP3 * (q11EdgeS005G008082P01LogY ^ 2)) = N3.frac (5518463384057938443077156998875690232160163495815341520726415877137973409225098911404481) (387232694404975880451538285999515209322803040256972252268429615895383644436787344998828277587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (387232694404975880451538285999515209322803040256972252268429615895383644436787344998828277587890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (387232694404975880451538285999515209322803040256972252268429615895383644436787344998828277587890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5518463384057938443077156998875690232160163495815341520726415877137973409225098911404481 : Int) * 387232694404975880451538285999515209322803040256972252268429615895383644436787344998828277587890625 = (5518463384057938443077156998875690232160163495815341520726415877137973409225098911404481 : Int) * 387232694404975880451538285999515209322803040256972252268429615895383644436787344998828277587890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P01LogP3 * (q11EdgeS005G008082P01LogY ^ 2)) = q11EdgeS005G008082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P01LogY ^ 2) 3 q11EdgeS005G008082P01LogP3 q11EdgeS005G008082P01LogP4 q11EdgeS005G008082P01LogP3_exact hBridge19
theorem q11EdgeS005G008082P01LogP5_exact : (q11EdgeS005G008082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G008082P01LogP5 := by
  have hBridge1 : q11EdgeS005G008082P01LogP5 = N3.frac (47563379699273827762729648446219400959376963009504851312333650184646421744070918667364374116934536863736809649) (1717770034961188949351656734508822892807137349130977552431818903861322080903111908125105176529788574301659240818023681640625) := by simp only [q11EdgeS005G008082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P01LogP4 = N3.frac (5518463384057938443077156998875690232160163495815341520726415877137973409225098911404481) (387232694404975880451538285999515209322803040256972252268429615895383644436787344998828277587890625) := by simp only [q11EdgeS005G008082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P01LogY = N3.frac (-92838319527) (2106184936025) := by simp only [q11EdgeS005G008082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2106184936025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2106184936025 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4436014984738633342800625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92838319527 : Int) * (-92838319527 : Int) * (4436014984738633342800625 : Int) = (8618953572597349503729 : Int) * 2106184936025 * 2106184936025 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogY) = N3.frac (8618953572597349503729) (4436014984738633342800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P01LogY ^ 2) = (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogY) := pow_two q11EdgeS005G008082P01LogY
  have hBridge10 : (q11EdgeS005G008082P01LogY ^ 2) = N3.frac (8618953572597349503729) (4436014984738633342800625) := hBridge9.trans hBridge8
  have hInt11 : (387232694404975880451538285999515209322803040256972252268429615895383644436787344998828277587890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4436014984738633342800625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1717770034961188949351656734508822892807137349130977552431818903861322080903111908125105176529788574301659240818023681640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5518463384057938443077156998875690232160163495815341520726415877137973409225098911404481 : Int) * (8618953572597349503729 : Int) * (1717770034961188949351656734508822892807137349130977552431818903861322080903111908125105176529788574301659240818023681640625 : Int) = (47563379699273827762729648446219400959376963009504851312333650184646421744070918667364374116934536863736809649 : Int) * 387232694404975880451538285999515209322803040256972252268429615895383644436787344998828277587890625 * 4436014984738633342800625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P01LogP4 * (q11EdgeS005G008082P01LogY ^ 2)) = N3.frac (47563379699273827762729648446219400959376963009504851312333650184646421744070918667364374116934536863736809649) (1717770034961188949351656734508822892807137349130977552431818903861322080903111908125105176529788574301659240818023681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1717770034961188949351656734508822892807137349130977552431818903861322080903111908125105176529788574301659240818023681640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1717770034961188949351656734508822892807137349130977552431818903861322080903111908125105176529788574301659240818023681640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (47563379699273827762729648446219400959376963009504851312333650184646421744070918667364374116934536863736809649 : Int) * 1717770034961188949351656734508822892807137349130977552431818903861322080903111908125105176529788574301659240818023681640625 = (47563379699273827762729648446219400959376963009504851312333650184646421744070918667364374116934536863736809649 : Int) * 1717770034961188949351656734508822892807137349130977552431818903861322080903111908125105176529788574301659240818023681640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P01LogP4 * (q11EdgeS005G008082P01LogY ^ 2)) = q11EdgeS005G008082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P01LogY ^ 2) 4 q11EdgeS005G008082P01LogP4 q11EdgeS005G008082P01LogP5 q11EdgeS005G008082P01LogP4_exact hBridge19
theorem q11EdgeS005G008082P01LogP6_exact : (q11EdgeS005G008082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G008082P01LogP6 := by
  have hBridge1 : q11EdgeS005G008082P01LogP6 = N3.frac (409946561383860404860726686221591733656266097334619203512529915156197176562744143513558050034828503099035591002466255568299888681121) (7620053615422840260865295827699533082316415857757425751350543381330963735949854719731628827583604600038517757479829327515523778610289096832275390625) := by simp only [q11EdgeS005G008082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P01LogP5 = N3.frac (47563379699273827762729648446219400959376963009504851312333650184646421744070918667364374116934536863736809649) (1717770034961188949351656734508822892807137349130977552431818903861322080903111908125105176529788574301659240818023681640625) := by simp only [q11EdgeS005G008082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P01LogY = N3.frac (-92838319527) (2106184936025) := by simp only [q11EdgeS005G008082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2106184936025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2106184936025 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4436014984738633342800625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-92838319527 : Int) * (-92838319527 : Int) * (4436014984738633342800625 : Int) = (8618953572597349503729 : Int) * 2106184936025 * 2106184936025 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogY) = N3.frac (8618953572597349503729) (4436014984738633342800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P01LogY ^ 2) = (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogY) := pow_two q11EdgeS005G008082P01LogY
  have hBridge10 : (q11EdgeS005G008082P01LogY ^ 2) = N3.frac (8618953572597349503729) (4436014984738633342800625) := hBridge9.trans hBridge8
  have hInt11 : (1717770034961188949351656734508822892807137349130977552431818903861322080903111908125105176529788574301659240818023681640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4436014984738633342800625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7620053615422840260865295827699533082316415857757425751350543381330963735949854719731628827583604600038517757479829327515523778610289096832275390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (47563379699273827762729648446219400959376963009504851312333650184646421744070918667364374116934536863736809649 : Int) * (8618953572597349503729 : Int) * (7620053615422840260865295827699533082316415857757425751350543381330963735949854719731628827583604600038517757479829327515523778610289096832275390625 : Int) = (409946561383860404860726686221591733656266097334619203512529915156197176562744143513558050034828503099035591002466255568299888681121 : Int) * 1717770034961188949351656734508822892807137349130977552431818903861322080903111908125105176529788574301659240818023681640625 * 4436014984738633342800625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P01LogP5 * (q11EdgeS005G008082P01LogY ^ 2)) = N3.frac (409946561383860404860726686221591733656266097334619203512529915156197176562744143513558050034828503099035591002466255568299888681121) (7620053615422840260865295827699533082316415857757425751350543381330963735949854719731628827583604600038517757479829327515523778610289096832275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7620053615422840260865295827699533082316415857757425751350543381330963735949854719731628827583604600038517757479829327515523778610289096832275390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7620053615422840260865295827699533082316415857757425751350543381330963735949854719731628827583604600038517757479829327515523778610289096832275390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (409946561383860404860726686221591733656266097334619203512529915156197176562744143513558050034828503099035591002466255568299888681121 : Int) * 7620053615422840260865295827699533082316415857757425751350543381330963735949854719731628827583604600038517757479829327515523778610289096832275390625 = (409946561383860404860726686221591733656266097334619203512529915156197176562744143513558050034828503099035591002466255568299888681121 : Int) * 7620053615422840260865295827699533082316415857757425751350543381330963735949854719731628827583604600038517757479829327515523778610289096832275390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P01LogP5 * (q11EdgeS005G008082P01LogY ^ 2)) = q11EdgeS005G008082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P01LogY ^ 2) 5 q11EdgeS005G008082P01LogP5 q11EdgeS005G008082P01LogP6 q11EdgeS005G008082P01LogP5_exact hBridge19
def q11EdgeS005G008082P01LogPositive : QI := ⟨((665130003733 : Rat) / 1099511627776), ((665130003735 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G008082P01LogPositive_exact : logPos q11EdgeS005G008082P01LogArgument q11EdgeS005G008082P01LogK = q11EdgeS005G008082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G008082P01LogArgument q11EdgeS005G008082P01LogK q11EdgeS005G008082P01LogDown q11EdgeS005G008082P01LogUp q11EdgeS005G008082P01LogY q11EdgeS005G008082P01LogH0 q11EdgeS005G008082P01LogP6 q11EdgeS005G008082P01LogPositive
    q11EdgeS005G008082P01LogDown_exact q11EdgeS005G008082P01LogUp_exact q11EdgeS005G008082P01LogY_exact q11EdgeS005G008082P01LogH0_exact q11EdgeS005G008082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P01LogDown = N3.frac (1006673308249) (1099511627776) := by simp only [q11EdgeS005G008082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G008082P01LogUp = N3.frac (503336654125) (549755813888) := by simp only [q11EdgeS005G008082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G008082P01LogY = N3.frac (-92838319527) (2106184936025) := by simp only [q11EdgeS005G008082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G008082P01LogH0 = N3.frac (132354056237230629836718555979720482188280671702540468838029572204914232453317135688090289693083275985958515155580846293000668) (132268292692011549100077568557179362746149575883085271537250055597321800229539616925633098592793720221227761542987823486328125) := by simp only [q11EdgeS005G008082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G008082P01LogP6 = N3.frac (409946561383860404860726686221591733656266097334619203512529915156197176562744143513558050034828503099035591002466255568299888681121) (7620053615422840260865295827699533082316415857757425751350543381330963735949854719731628827583604600038517757479829327515523778610289096832275390625) := by simp only [q11EdgeS005G008082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1006673308249 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G008082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2106184936025 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-92838319527 : Int) * 1 < (0 : Int) * 2106184936025 := by decide +kernel
  have hBridge16 : q11EdgeS005G008082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G008082P01LogY) = N3.frac (92838319527) (2106184936025) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-92838319527) (2106184936025))
  have hInt18 : (2106184936025 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (132268292692011549100077568557179362746149575883085271537250055597321800229539616925633098592793720221227761542987823486328125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (278581485581660319569908020054140367679949312796396835512302761752672908977790728389717554942285759150168341792371764296905994415283203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-92838319527 : Int) * (132354056237230629836718555979720482188280671702540468838029572204914232453317135688090289693083275985958515155580846293000668 : Int) * (278581485581660319569908020054140367679949312796396835512302761752672908977790728389717554942285759150168341792371764296905994415283203125 : Int) = (-12287528163646544526372737137215326657542113174278639143633375833434945432131009354075341322952459937804342595380286725430669479408444036 : Int) * 2106184936025 * 132268292692011549100077568557179362746149575883085271537250055597321800229539616925633098592793720221227761542987823486328125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogH0) = N3.frac (-12287528163646544526372737137215326657542113174278639143633375833434945432131009354075341322952459937804342595380286725430669479408444036) (278581485581660319569908020054140367679949312796396835512302761752672908977790728389717554942285759150168341792371764296905994415283203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (278581485581660319569908020054140367679949312796396835512302761752672908977790728389717554942285759150168341792371764296905994415283203125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (278581485581660319569908020054140367679949312796396835512302761752672908977790728389717554942285759150168341792371764296905994415283203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-12287528163646544526372737137215326657542113174278639143633375833434945432131009354075341322952459937804342595380286725430669479408444036 : Int) * (278581485581660319569908020054140367679949312796396835512302761752672908977790728389717554942285759150168341792371764296905994415283203125 : Int) = (-24575056327293089052745474274430653315084226348557278287266751666869890864262018708150682645904919875608685190760573450861338958816888072 : Int) * 1 * 278581485581660319569908020054140367679949312796396835512302761752672908977790728389717554942285759150168341792371764296905994415283203125 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogH0)) = N3.frac (-24575056327293089052745474274430653315084226348557278287266751666869890864262018708150682645904919875608685190760573450861338958816888072) (278581485581660319569908020054140367679949312796396835512302761752672908977790728389717554942285759150168341792371764296905994415283203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2106184936025 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (7620053615422840260865295827699533082316415857757425751350543381330963735949854719731628827583604600038517757479829327515523778610289096832275390625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16049242136506424768154367404006040507900971392178119256076931768957543035553139755486004967393220009871021235573480797401202221846678004818440973758697509765625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (92838319527 : Int) * (409946561383860404860726686221591733656266097334619203512529915156197176562744143513558050034828503099035591002466255568299888681121 : Int) * (16049242136506424768154367404006040507900971392178119256076931768957543035553139755486004967393220009871021235573480797401202221846678004818440973758697509765625 : Int) = (38058749854749751567223728028856001695722311930088660654566493011417233591947276359459646705796462049355375923032248479485068037536442010549767 : Int) * 2106184936025 * 7620053615422840260865295827699533082316415857757425751350543381330963735949854719731628827583604600038517757479829327515523778610289096832275390625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G008082P01LogY) * q11EdgeS005G008082P01LogP6) = N3.frac (38058749854749751567223728028856001695722311930088660654566493011417233591947276359459646705796462049355375923032248479485068037536442010549767) (16049242136506424768154367404006040507900971392178119256076931768957543035553139755486004967393220009871021235573480797401202221846678004818440973758697509765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2106184936025 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2106184936025 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4436014984738633342800625 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-92838319527 : Int) * (-92838319527 : Int) * (4436014984738633342800625 : Int) = (8618953572597349503729 : Int) * 2106184936025 * 2106184936025 := by decide +kernel
  have hBridge37 : (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogY) = N3.frac (8618953572597349503729) (4436014984738633342800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G008082P01LogY ^ 2) = (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogY) := pow_two q11EdgeS005G008082P01LogY
  have hBridge39 : (q11EdgeS005G008082P01LogY ^ 2) = N3.frac (8618953572597349503729) (4436014984738633342800625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4436014984738633342800625 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4436014984738633342800625 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4436014984738633342800625 - (8618953572597349503729 : Int) * 1) * (4436014984738633342800625 : Int) = (4427396031166035993296896 : Int) * 1 * 4436014984738633342800625 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G008082P01LogY ^ 2)) = N3.frac (4427396031166035993296896) (4436014984738633342800625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (16049242136506424768154367404006040507900971392178119256076931768957543035553139755486004967393220009871021235573480797401202221846678004818440973758697509765625 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4436014984738633342800625 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (16018059267799755570476341266422196133122971259572265059618866047174864006363675917154314265983774096748640342023377724933731571030126755840000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4427396031166035993296896 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (38058749854749751567223728028856001695722311930088660654566493011417233591947276359459646705796462049355375923032248479485068037536442010549767 : Int) * 4436014984738633342800625 * (16018059267799755570476341266422196133122971259572265059618866047174864006363675917154314265983774096748640342023377724933731571030126755840000000000000000000000 : Int) = (38058749854749751567223728028856001695722311930088660654566493011417233591947276359459646705796462049355375923032248479485068037536442010549767 : Int) * 16049242136506424768154367404006040507900971392178119256076931768957543035553139755486004967393220009871021235573480797401202221846678004818440973758697509765625 * (4427396031166035993296896 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G008082P01LogY) * q11EdgeS005G008082P01LogP6) / ((1 : Rat) - (q11EdgeS005G008082P01LogY ^ 2))) = N3.frac (38058749854749751567223728028856001695722311930088660654566493011417233591947276359459646705796462049355375923032248479485068037536442010549767) (16018059267799755570476341266422196133122971259572265059618866047174864006363675917154314265983774096748640342023377724933731571030126755840000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (16018059267799755570476341266422196133122971259572265059618866047174864006363675917154314265983774096748640342023377724933731571030126755840000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (8009029633899877785238170633211098066561485629786132529809433023587432003181837958577157132991887048374320171011688862466865785515063377920000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (38058749854749751567223728028856001695722311930088660654566493011417233591947276359459646705796462049355375923032248479485068037536442010549767 : Int) * (8009029633899877785238170633211098066561485629786132529809433023587432003181837958577157132991887048374320171011688862466865785515063377920000000000000000000000 : Int) = (38058749854749751567223728028856001695722311930088660654566493011417233591947276359459646705796462049355375923032248479485068037536442010549767 : Int) * 1 * 16018059267799755570476341266422196133122971259572265059618866047174864006363675917154314265983774096748640342023377724933731571030126755840000000000000000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G008082P01LogY) * q11EdgeS005G008082P01LogP6) / ((1 : Rat) - (q11EdgeS005G008082P01LogY ^ 2)))) = N3.frac (38058749854749751567223728028856001695722311930088660654566493011417233591947276359459646705796462049355375923032248479485068037536442010549767) (8009029633899877785238170633211098066561485629786132529809433023587432003181837958577157132991887048374320171011688862466865785515063377920000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G008082P01LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G008082P01LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G008082P01LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G008082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((503336654125 : Int) * 1099511627776 - (1006673308249 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G008082P01LogUp - q11EdgeS005G008082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1006673308249 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1006673308249 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1006673308249 : Int) = (1 : Int) * 1099511627776 * (1006673308249 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G008082P01LogUp - q11EdgeS005G008082P01LogDown) / q11EdgeS005G008082P01LogDown) = N3.frac (1) (1006673308249) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (278581485581660319569908020054140367679949312796396835512302761752672908977790728389717554942285759150168341792371764296905994415283203125 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (8009029633899877785238170633211098066561485629786132529809433023587432003181837958577157132991887048374320171011688862466865785515063377920000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (17619865194579731127523975393064415746435268385529491565580752651892350407000043508869745692582151506423504376225715497427104728133139431424000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-24575056327293089052745474274430653315084226348557278287266751666869890864262018708150682645904919875608685190760573450861338958816888072 : Int) * 8009029633899877785238170633211098066561485629786132529809433023587432003181837958577157132991887048374320171011688862466865785515063377920000000000000000000000 - (38058749854749751567223728028856001695722311930088660654566493011417233591947276359459646705796462049355375923032248479485068037536442010549767 : Int) * 278581485581660319569908020054140367679949312796396835512302761752672908977790728389717554942285759150168341792371764296905994415283203125) * (17619865194579731127523975393064415746435268385529491565580752651892350407000043508869745692582151506423504376225715497427104728133139431424000000000000000000000 : Int) = (-1554335812130560131350451672193523625560142585330321317907114995508586655319232030930063263753269887293489929218967256925948574587672555443545660290476341738409 : Int) * 278581485581660319569908020054140367679949312796396835512302761752672908977790728389717554942285759150168341792371764296905994415283203125 * 8009029633899877785238170633211098066561485629786132529809433023587432003181837958577157132991887048374320171011688862466865785515063377920000000000000000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G008082P01LogY) * q11EdgeS005G008082P01LogP6) / ((1 : Rat) - (q11EdgeS005G008082P01LogY ^ 2))))) = N3.frac (-1554335812130560131350451672193523625560142585330321317907114995508586655319232030930063263753269887293489929218967256925948574587672555443545660290476341738409) (17619865194579731127523975393064415746435268385529491565580752651892350407000043508869745692582151506423504376225715497427104728133139431424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G008082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (17619865194579731127523975393064415746435268385529491565580752651892350407000043508869745692582151506423504376225715497427104728133139431424000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (17619865194579731127523975393064415746435268385529491565580752651892350407000043508869745692582151506423504376225715497427104728133139431424000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1554335812130560131350451672193523625560142585330321317907114995508586655319232030930063263753269887293489929218967256925948574587672555443545660290476341738409 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 17619865194579731127523975393064415746435268385529491565580752651892350407000043508869745692582151506423504376225715497427104728133139431424000000000000000000000) * (17619865194579731127523975393064415746435268385529491565580752651892350407000043508869745692582151506423504376225715497427104728133139431424000000000000000000000 : Int) = (10658824069338692653115788711376546393984407219592621938505717967495923983828305826343331195683727483499729801835428304585108166121511930391777747729838791181399 : Int) * 17619865194579731127523975393064415746435268385529491565580752651892350407000043508869745692582151506423504376225715497427104728133139431424000000000000000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G008082P01LogY) * q11EdgeS005G008082P01LogP6) / ((1 : Rat) - (q11EdgeS005G008082P01LogY ^ 2))))) + ((q11EdgeS005G008082P01LogK : Rat) * L2.lo)) = N3.frac (10658824069338692653115788711376546393984407219592621938505717967495923983828305826343331195683727483499729801835428304585108166121511930391777747729838791181399) (17619865194579731127523975393064415746435268385529491565580752651892350407000043508869745692582151506423504376225715497427104728133139431424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (278581485581660319569908020054140367679949312796396835512302761752672908977790728389717554942285759150168341792371764296905994415283203125 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (8009029633899877785238170633211098066561485629786132529809433023587432003181837958577157132991887048374320171011688862466865785515063377920000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (12585617996128379376802839566474582676025191703949636832557680465637393147857173934906961208987251076016788840161225355305074805809385308160000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-24575056327293089052745474274430653315084226348557278287266751666869890864262018708150682645904919875608685190760573450861338958816888072 : Int) * 8009029633899877785238170633211098066561485629786132529809433023587432003181837958577157132991887048374320171011688862466865785515063377920000000000000000000000 + (38058749854749751567223728028856001695722311930088660654566493011417233591947276359459646705796462049355375923032248479485068037536442010549767 : Int) * 278581485581660319569908020054140367679949312796396835512302761752672908977790728389717554942285759150168341792371764296905994415283203125) * (12585617996128379376802839566474582676025191703949636832557680465637393147857173934906961208987251076016788840161225355305074805809385308160000000000000000000000 : Int) = (-1110239865807542831351394508067583378411242327402795611949244645084628410876187700495882470846609932622174588367524456973067509461270889792318782235808210942453 : Int) * 278581485581660319569908020054140367679949312796396835512302761752672908977790728389717554942285759150168341792371764296905994415283203125 * 8009029633899877785238170633211098066561485629786132529809433023587432003181837958577157132991887048374320171011688862466865785515063377920000000000000000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082P01LogY) * q11EdgeS005G008082P01LogP6) / ((1 : Rat) - (q11EdgeS005G008082P01LogY ^ 2))))) = N3.frac (-1110239865807542831351394508067583378411242327402795611949244645084628410876187700495882470846609932622174588367524456973067509461270889792318782235808210942453) (12585617996128379376802839566474582676025191703949636832557680465637393147857173934906961208987251076016788840161225355305074805809385308160000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (12585617996128379376802839566474582676025191703949636832557680465637393147857173934906961208987251076016788840161225355305074805809385308160000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1006673308249 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (88099325972898655637619876965322078732176341927647457827903763259461752035000217544348728462910757532117521881128577487135523640665697157120000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-1110239865807542831351394508067583378411242327402795611949244645084628410876187700495882470846609932622174588367524456973067509461270889792318782235808210942453 : Int) * 1006673308249 + (1 : Int) * 12585617996128379376802839566474582676025191703949636832557680465637393147857173934906961208987251076016788840161225355305074805809385308160000000000000000000000) * (88099325972898655637619876965322078732176341927647457827903763259461752035000217544348728462910757532117521881128577487135523640665697157120000000000000000000000 : Int) = (-7771679060565284510122576524432221387348317684014948652356158552426173924005079130651443647925109801459372024636286775980457306805515625666231475650657476597171 : Int) * 12585617996128379376802839566474582676025191703949636832557680465637393147857173934906961208987251076016788840161225355305074805809385308160000000000000000000000 * 1006673308249 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082P01LogY) * q11EdgeS005G008082P01LogP6) / ((1 : Rat) - (q11EdgeS005G008082P01LogY ^ 2))))) + ((q11EdgeS005G008082P01LogUp - q11EdgeS005G008082P01LogDown) / q11EdgeS005G008082P01LogDown)) = N3.frac (-7771679060565284510122576524432221387348317684014948652356158552426173924005079130651443647925109801459372024636286775980457306805515625666231475650657476597171) (88099325972898655637619876965322078732176341927647457827903763259461752035000217544348728462910757532117521881128577487135523640665697157120000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G008082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (88099325972898655637619876965322078732176341927647457827903763259461752035000217544348728462910757532117521881128577487135523640665697157120000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (88099325972898655637619876965322078732176341927647457827903763259461752035000217544348728462910757532117521881128577487135523640665697157120000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-7771679060565284510122576524432221387348317684014948652356158552426173924005079130651443647925109801459372024636286775980457306805515625666231475650657476597171 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 88099325972898655637619876965322078732176341927647457827903763259461752035000217544348728462910757532117521881128577487135523640665697157120000000000000000000000) * (88099325972898655637619876965322078732176341927647457827903763259461752035000217544348728462910757532117521881128577487135523640665697157120000000000000000000000 : Int) = (53294120346780979412296724719391027366012051217565089708440182604524026729560513918974990401294877270051075359098601789106943918621535380997521088091583885158989 : Int) * 88099325972898655637619876965322078732176341927647457827903763259461752035000217544348728462910757532117521881128577487135523640665697157120000000000000000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082P01LogY) * q11EdgeS005G008082P01LogP6) / ((1 : Rat) - (q11EdgeS005G008082P01LogY ^ 2))))) + ((q11EdgeS005G008082P01LogUp - q11EdgeS005G008082P01LogDown) / q11EdgeS005G008082P01LogDown)) + ((q11EdgeS005G008082P01LogK : Rat) * L2.hi)) = N3.frac (53294120346780979412296724719391027366012051217565089708440182604524026729560513918974990401294877270051075359098601789106943918621535380997521088091583885158989) (88099325972898655637619876965322078732176341927647457827903763259461752035000217544348728462910757532117521881128577487135523640665697157120000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17619865194579731127523975393064415746435268385529491565580752651892350407000043508869745692582151506423504376225715497427104728133139431424000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (665130003733 : Int) * 17619865194579731127523975393064415746435268385529491565580752651892350407000043508869745692582151506423504376225715497427104728133139431424000000000000000000000 ≤ (10658824069338692653115788711376546393984407219592621938505717967495923983828305826343331195683727483499729801835428304585108166121511930391777747729838791181399 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (10658824069338692653115788711376546393984407219592621938505717967495923983828305826343331195683727483499729801835428304585108166121511930391777747729838791181399 : Int) * 1099511627776 < ((665130003733 : Int)+1) * 17619865194579731127523975393064415746435268385529491565580752651892350407000043508869745692582151506423504376225715497427104728133139431424000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G008082P01LogY) * q11EdgeS005G008082P01LogP6) / ((1 : Rat) - (q11EdgeS005G008082P01LogY ^ 2))))) + ((q11EdgeS005G008082P01LogK : Rat) * L2.lo))) = N3.frac (665130003733) 1099511627776 := root129_rdn_cert (665130003733 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (88099325972898655637619876965322078732176341927647457827903763259461752035000217544348728462910757532117521881128577487135523640665697157120000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((665130003735 : Int)-1) * 88099325972898655637619876965322078732176341927647457827903763259461752035000217544348728462910757532117521881128577487135523640665697157120000000000000000000000 < (53294120346780979412296724719391027366012051217565089708440182604524026729560513918974990401294877270051075359098601789106943918621535380997521088091583885158989 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (53294120346780979412296724719391027366012051217565089708440182604524026729560513918974990401294877270051075359098601789106943918621535380997521088091583885158989 : Int) * 1099511627776 ≤ (665130003735 : Int) * 88099325972898655637619876965322078732176341927647457827903763259461752035000217544348728462910757532117521881128577487135523640665697157120000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082P01LogY) * q11EdgeS005G008082P01LogP6) / ((1 : Rat) - (q11EdgeS005G008082P01LogY ^ 2))))) + ((q11EdgeS005G008082P01LogUp - q11EdgeS005G008082P01LogDown) / q11EdgeS005G008082P01LogDown)) + ((q11EdgeS005G008082P01LogK : Rat) * L2.hi))) = N3.frac (665130003735) 1099511627776 := root129_rup_cert (665130003735 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G008082P01LogPositive.lo = N3.frac (665130003733) (1099511627776) := by simp only [q11EdgeS005G008082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G008082P01LogPositive.hi = N3.frac (665130003735) (1099511627776) := by simp only [q11EdgeS005G008082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (665130003733 : Int) * 1099511627776 = (665130003733 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G008082P01LogY) * q11EdgeS005G008082P01LogP6) / ((1 : Rat) - (q11EdgeS005G008082P01LogY ^ 2))))) + ((q11EdgeS005G008082P01LogK : Rat) * L2.lo))) = q11EdgeS005G008082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (665130003735 : Int) * 1099511627776 = (665130003735 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G008082P01LogY * q11EdgeS005G008082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082P01LogY) * q11EdgeS005G008082P01LogP6) / ((1 : Rat) - (q11EdgeS005G008082P01LogY ^ 2))))) + ((q11EdgeS005G008082P01LogUp - q11EdgeS005G008082P01LogDown) / q11EdgeS005G008082P01LogDown)) + ((q11EdgeS005G008082P01LogK : Rat) * L2.hi))) = q11EdgeS005G008082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G008082P01LogValue : QI := ⟨((665130003733 : Rat) / 1099511627776), ((665130003735 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G008082P01LogValue_exact : logI q11EdgeS005G008082P01LogArgument = q11EdgeS005G008082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G008082P01LogArgument q11EdgeS005G008082P01LogK q11EdgeS005G008082P01LogPositive q11EdgeS005G008082P01LogValue q11EdgeS005G008082P01LogK_exact q11EdgeS005G008082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P01LogArgument = N3.frac (3006913340453455520787219987043969888539089) (1642109785989467266555552503568690506250000) := by simp only [q11EdgeS005G008082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1642109785989467266555552503568690506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1642109785989467266555552503568690506250000 < (3006913340453455520787219987043969888539089 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G008082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082P01LogPositive.lo = N3.frac (665130003733) (1099511627776) := by simp only [q11EdgeS005G008082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G008082P01LogPositive.hi = N3.frac (665130003735) (1099511627776) := by simp only [q11EdgeS005G008082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G008082P01LogValue.lo = N3.frac (665130003733) (1099511627776) := by simp only [q11EdgeS005G008082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G008082P01LogValue.hi = N3.frac (665130003735) (1099511627776) := by simp only [q11EdgeS005G008082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (665130003733 : Int) * 1099511627776 = (665130003733 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G008082P01LogPositive.lo = q11EdgeS005G008082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (665130003735 : Int) * 1099511627776 = (665130003735 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G008082P01LogPositive.hi = q11EdgeS005G008082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G008082P01AtanMagnitude : Rat := ((924858344557657961783 : Rat) / 1466816410787500000000)
def q11EdgeS005G008082P01AtanReduced : Rat := ((924858344557657961783 : Rat) / 1466816410787500000000)
def q11EdgeS005G008082P01AtanRatio : Rat := ((-701015854131868152868 : Rat) / 8641840676822973885349)
def q11EdgeS005G008082P01AtanDown : Rat := ((-44595538827 : Rat) / 549755813888)
def q11EdgeS005G008082P01AtanUp : Rat := ((-89191077653 : Rat) / 1099511627776)
def q11EdgeS005G008082P01AtanIndex : Nat := 3
theorem q11EdgeS005G008082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G008082P01AtanArgument = q11EdgeS005G008082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G008082P01AtanArgument = N3.frac (924858344557657961783) (1466816410787500000000) := by simp only [q11EdgeS005G008082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1466816410787500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1466816410787500000000 ≤ (924858344557657961783 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G008082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G008082P01AtanMagnitude = N3.frac (924858344557657961783) (1466816410787500000000) := by simp only [q11EdgeS005G008082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1466816410787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1466816410787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (924858344557657961783 : Int) * 1466816410787500000000 = (924858344557657961783 : Int) * 1466816410787500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G008082P01AtanArgument = q11EdgeS005G008082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G008082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G008082P01AtanMagnitude = q11EdgeS005G008082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G008082P01AtanMagnitude = N3.frac (924858344557657961783) (1466816410787500000000) := by simp only [q11EdgeS005G008082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1466816410787500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (924858344557657961783 : Int) * 1 ≤ (1 : Int) * 1466816410787500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G008082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G008082P01AtanReduced = N3.frac (924858344557657961783) (1466816410787500000000) := by simp only [q11EdgeS005G008082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1466816410787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1466816410787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (924858344557657961783 : Int) * 1466816410787500000000 = (924858344557657961783 : Int) * 1466816410787500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G008082P01AtanMagnitude = q11EdgeS005G008082P01AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G008082P01AtanIndex_exact : atIdx q11EdgeS005G008082P01AtanReduced = q11EdgeS005G008082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G008082P01AtanReduced = N3.frac (924858344557657961783) (1466816410787500000000) := by simp only [q11EdgeS005G008082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (1466816410787500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 1466816410787500000000 ≤ (924858344557657961783 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G008082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (1466816410787500000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 1466816410787500000000 ≤ (924858344557657961783 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G008082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (1466816410787500000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 1466816410787500000000 ≤ (924858344557657961783 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G008082P01AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G008082P01AtanIndex]
theorem q11EdgeS005G008082P01AtanRatio_exact : (q11EdgeS005G008082P01AtanReduced - (q11EdgeS005G008082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G008082P01AtanReduced * ((q11EdgeS005G008082P01AtanIndex : Rat) / 4)) = q11EdgeS005G008082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G008082P01AtanReduced = N3.frac (924858344557657961783) (1466816410787500000000) := by simp only [q11EdgeS005G008082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G008082P01AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G008082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G008082P01AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G008082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1466816410787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1466816410787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((924858344557657961783 : Int) * 4 - (3 : Int) * 1466816410787500000000) * (1466816410787500000000 : Int) = (-175253963532967038217 : Int) * 1466816410787500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G008082P01AtanReduced - ((q11EdgeS005G008082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-175253963532967038217) (1466816410787500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1466816410787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5867265643150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (924858344557657961783 : Int) * (3 : Int) * (5867265643150000000000 : Int) = (2774575033672973885349 : Int) * 1466816410787500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082P01AtanReduced * ((q11EdgeS005G008082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (2774575033672973885349) (5867265643150000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (5867265643150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5867265643150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 5867265643150000000000 + (2774575033672973885349 : Int) * 1) * (5867265643150000000000 : Int) = (8641840676822973885349 : Int) * 1 * 5867265643150000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G008082P01AtanReduced * ((q11EdgeS005G008082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8641840676822973885349) (5867265643150000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1466816410787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5867265643150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8641840676822973885349 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8641840676822973885349 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-175253963532967038217 : Int) * 5867265643150000000000 * (8641840676822973885349 : Int) = (-701015854131868152868 : Int) * 1466816410787500000000 * (8641840676822973885349 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G008082P01AtanReduced - ((q11EdgeS005G008082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G008082P01AtanReduced * ((q11EdgeS005G008082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-701015854131868152868) (8641840676822973885349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G008082P01AtanRatio = N3.frac (-701015854131868152868) (8641840676822973885349) := by simp only [q11EdgeS005G008082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (8641840676822973885349 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (8641840676822973885349 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-701015854131868152868 : Int) * 8641840676822973885349 = (-701015854131868152868 : Int) * 8641840676822973885349 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G008082P01AtanReduced - ((q11EdgeS005G008082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G008082P01AtanReduced * ((q11EdgeS005G008082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G008082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G008082P01AtanDown_exact : rdn q11EdgeS005G008082P01AtanRatio = q11EdgeS005G008082P01AtanDown := by
  have hBridge1 : q11EdgeS005G008082P01AtanRatio = N3.frac (-701015854131868152868) (8641840676822973885349) := by simp only [q11EdgeS005G008082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (8641840676822973885349 : Nat) := by decide +kernel
  have hInt3 : (-89191077654 : Int) * 8641840676822973885349 ≤ (-701015854131868152868 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-701015854131868152868 : Int) * 1099511627776 < ((-89191077654 : Int)+1) * 8641840676822973885349 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G008082P01AtanRatio) = N3.frac (-89191077654) 1099511627776 := root129_rdn_cert (-89191077654 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G008082P01AtanDown = N3.frac (-44595538827) (549755813888) := by simp only [q11EdgeS005G008082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-89191077654 : Int) * 549755813888 = (-44595538827 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G008082P01AtanRatio) = q11EdgeS005G008082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G008082P01AtanUp_exact : rup q11EdgeS005G008082P01AtanRatio = q11EdgeS005G008082P01AtanUp := by
  have hBridge1 : q11EdgeS005G008082P01AtanRatio = N3.frac (-701015854131868152868) (8641840676822973885349) := by simp only [q11EdgeS005G008082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (8641840676822973885349 : Nat) := by decide +kernel
  have hInt3 : ((-89191077653 : Int)-1) * 8641840676822973885349 < (-701015854131868152868 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-701015854131868152868 : Int) * 1099511627776 ≤ (-89191077653 : Int) * 8641840676822973885349 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G008082P01AtanRatio) = N3.frac (-89191077653) 1099511627776 := root129_rup_cert (-89191077653 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G008082P01AtanUp = N3.frac (-89191077653) (1099511627776) := by simp only [q11EdgeS005G008082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-89191077653 : Int) * 1099511627776 = (-89191077653 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G008082P01AtanRatio) = q11EdgeS005G008082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G008082P01AtanH0 : Rat := ((138392040686079165658870262928129448385915627645114138780416353270941007228359535520848785103656101027341458120656582339 : Rat) / (55 * 2 ^ 390))
def q11EdgeS005G008082P01AtanH1 : Rat := ((457100114355194157607893339054627213143837758892780451154606651067062948333849283775866964936367 : Rat) / (165 * 2 ^ 312))
def q11EdgeS005G008082P01AtanH2 : Rat := ((302256767096261173359909853173085974984007367775066204493982372572034099 : Rat) / (55 * 2 ^ 234))
def q11EdgeS005G008082P01AtanH3 : Rat := ((999667604414354659333065678315160434425685063255 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G008082P01AtanH4 : Rat := ((3306647145190796049618623 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G008082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G008082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G008082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G008082P01AtanP1 : Rat := ((1988762083270464535929 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G008082P01AtanP2 : Rat := ((3955174623854278116776723825409289331893041 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G008082P01AtanP3 : Rat := ((7865901324634910105141098985112023257993603610000544793129570089 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G008082P01AtanP4 : Rat := ((15643406305180830386648848363480193296985181766652497733948344350005101868688664227681 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G008082P01AtanP5 : Rat := ((31111013312937748558100984899857852760665849301833754991827269291338490516482479373627702085645644860850649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G008082P01AtanP6 : Rat := ((61872403648893233449703810269225721434667005609458894733717163244616319834244619048896165375599608119156396606771781561963467921 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G008082P01AtanH6_exact : hsum (-q11EdgeS005G008082P01AtanDown ^ 2) 6 0 = q11EdgeS005G008082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G008082P01AtanDown = N3.frac (-44595538827) (549755813888) := by simp only [q11EdgeS005G008082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44595538827 : Int) * (-44595538827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1988762083270464535929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G008082P01AtanDown * q11EdgeS005G008082P01AtanDown) = N3.frac (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P01AtanDown ^ 2) = (q11EdgeS005G008082P01AtanDown * q11EdgeS005G008082P01AtanDown) := pow_two q11EdgeS005G008082P01AtanDown
  have hBridge8 : (q11EdgeS005G008082P01AtanDown ^ 2) = N3.frac (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P01AtanDown ^ 2)) = N3.frac (-1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G008082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G008082P01AtanH5_exact : hsum (-q11EdgeS005G008082P01AtanDown ^ 2) 5 1 = q11EdgeS005G008082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G008082P01AtanDown = N3.frac (-44595538827) (549755813888) := by simp only [q11EdgeS005G008082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44595538827 : Int) * (-44595538827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1988762083270464535929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G008082P01AtanDown * q11EdgeS005G008082P01AtanDown) = N3.frac (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P01AtanDown ^ 2) = (q11EdgeS005G008082P01AtanDown * q11EdgeS005G008082P01AtanDown) := pow_two q11EdgeS005G008082P01AtanDown
  have hBridge8 : (q11EdgeS005G008082P01AtanDown ^ 2) = N3.frac (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P01AtanDown ^ 2)) = N3.frac (-1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1988762083270464535929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P01AtanDown ^ 2)) * q11EdgeS005G008082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G008082P01AtanDown ^ 2)) * q11EdgeS005G008082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G008082P01AtanDown ^ 2)) * q11EdgeS005G008082P01AtanH6)) = q11EdgeS005G008082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P01AtanDown ^ 2) 5 0 q11EdgeS005G008082P01AtanH6 q11EdgeS005G008082P01AtanH5 q11EdgeS005G008082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_861033365f99fa12 : q11EdgeS005G008082P01AtanH4 = N3.frac (3306647145190796049618623) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G008082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P01AtanH4_exact : hsum (-q11EdgeS005G008082P01AtanDown ^ 2) 4 2 = q11EdgeS005G008082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G008082P01AtanDown = N3.frac (-44595538827) (549755813888) := by simp only [q11EdgeS005G008082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44595538827 : Int) * (-44595538827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1988762083270464535929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G008082P01AtanDown * q11EdgeS005G008082P01AtanDown) = N3.frac (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P01AtanDown ^ 2) = (q11EdgeS005G008082P01AtanDown * q11EdgeS005G008082P01AtanDown) := pow_two q11EdgeS005G008082P01AtanDown
  have hBridge8 : (q11EdgeS005G008082P01AtanDown ^ 2) = N3.frac (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P01AtanDown ^ 2)) = N3.frac (-1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P01AtanH4 = N3.frac (3306647145190796049618623) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_861033365f99fa12
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1988762083270464535929 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1988762083270464535929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P01AtanDown ^ 2)) * q11EdgeS005G008082P01AtanH5) = N3.frac (-1988762083270464535929) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1988762083270464535929 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3306647145190796049618623 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G008082P01AtanDown ^ 2)) * q11EdgeS005G008082P01AtanH5)) = N3.frac (3306647145190796049618623) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3306647145190796049618623 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3306647145190796049618623 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G008082P01AtanDown ^ 2)) * q11EdgeS005G008082P01AtanH5)) = q11EdgeS005G008082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P01AtanDown ^ 2) 4 1 q11EdgeS005G008082P01AtanH5 q11EdgeS005G008082P01AtanH4 q11EdgeS005G008082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_77cb62b1ff02fcde : q11EdgeS005G008082P01AtanH3 = N3.frac (999667604414354659333065678315160434425685063255) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G008082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P01AtanH3_exact : hsum (-q11EdgeS005G008082P01AtanDown ^ 2) 3 3 = q11EdgeS005G008082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G008082P01AtanDown = N3.frac (-44595538827) (549755813888) := by simp only [q11EdgeS005G008082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44595538827 : Int) * (-44595538827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1988762083270464535929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G008082P01AtanDown * q11EdgeS005G008082P01AtanDown) = N3.frac (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P01AtanDown ^ 2) = (q11EdgeS005G008082P01AtanDown * q11EdgeS005G008082P01AtanDown) := pow_two q11EdgeS005G008082P01AtanDown
  have hBridge8 : (q11EdgeS005G008082P01AtanDown ^ 2) = N3.frac (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P01AtanDown ^ 2)) = N3.frac (-1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P01AtanH3 = N3.frac (999667604414354659333065678315160434425685063255) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_77cb62b1ff02fcde
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P01AtanH4 = N3.frac (3306647145190796049618623) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_861033365f99fa12
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1988762083270464535929 : Int) * (3306647145190796049618623 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-730681607234442418852520596754877369681222863 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P01AtanDown ^ 2)) * q11EdgeS005G008082P01AtanH4) = N3.frac (-730681607234442418852520596754877369681222863) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-730681607234442418852520596754877369681222863 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (999667604414354659333065678315160434425685063255 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G008082P01AtanDown ^ 2)) * q11EdgeS005G008082P01AtanH4)) = N3.frac (999667604414354659333065678315160434425685063255) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (999667604414354659333065678315160434425685063255 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (999667604414354659333065678315160434425685063255 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G008082P01AtanDown ^ 2)) * q11EdgeS005G008082P01AtanH4)) = q11EdgeS005G008082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P01AtanDown ^ 2) 3 2 q11EdgeS005G008082P01AtanH4 q11EdgeS005G008082P01AtanH3 q11EdgeS005G008082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_494bfb7c35a7c02c : q11EdgeS005G008082P01AtanH2 = N3.frac (302256767096261173359909853173085974984007367775066204493982372572034099) (((55 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G008082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P01AtanH2_exact : hsum (-q11EdgeS005G008082P01AtanDown ^ 2) 2 4 = q11EdgeS005G008082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G008082P01AtanDown = N3.frac (-44595538827) (549755813888) := by simp only [q11EdgeS005G008082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44595538827 : Int) * (-44595538827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1988762083270464535929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G008082P01AtanDown * q11EdgeS005G008082P01AtanDown) = N3.frac (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P01AtanDown ^ 2) = (q11EdgeS005G008082P01AtanDown * q11EdgeS005G008082P01AtanDown) := pow_two q11EdgeS005G008082P01AtanDown
  have hBridge8 : (q11EdgeS005G008082P01AtanDown ^ 2) = N3.frac (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P01AtanDown ^ 2)) = N3.frac (-1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P01AtanH2 = N3.frac (302256767096261173359909853173085974984007367775066204493982372572034099) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_494bfb7c35a7c02c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P01AtanH3 = N3.frac (999667604414354659333065678315160434425685063255) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_77cb62b1ff02fcde
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1988762083270464535929 : Int) * (999667604414354659333065678315160434425685063255 : Int) * (((11 * 2 ^ 234 : Nat) : Int) : Int) = (-284014432504726657443880953420628984768285400086160786633738655026985 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P01AtanDown ^ 2)) * q11EdgeS005G008082P01AtanH3) = N3.frac (-284014432504726657443880953420628984768285400086160786633738655026985) (((11 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 234 : Nat) : Int) + (-284014432504726657443880953420628984768285400086160786633738655026985 : Int) * 5) * (((55 * 2 ^ 234 : Nat) : Int) : Int) = (302256767096261173359909853173085974984007367775066204493982372572034099 : Int) * 5 * ((11 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G008082P01AtanDown ^ 2)) * q11EdgeS005G008082P01AtanH3)) = N3.frac (302256767096261173359909853173085974984007367775066204493982372572034099) (((55 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (302256767096261173359909853173085974984007367775066204493982372572034099 : Int) * ((55 * 2 ^ 234 : Nat) : Int) = (302256767096261173359909853173085974984007367775066204493982372572034099 : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G008082P01AtanDown ^ 2)) * q11EdgeS005G008082P01AtanH3)) = q11EdgeS005G008082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P01AtanDown ^ 2) 2 3 q11EdgeS005G008082P01AtanH3 q11EdgeS005G008082P01AtanH2 q11EdgeS005G008082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f083fe1710e8c83e : q11EdgeS005G008082P01AtanH1 = N3.frac (457100114355194157607893339054627213143837758892780451154606651067062948333849283775866964936367) (((165 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G008082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P01AtanH1_exact : hsum (-q11EdgeS005G008082P01AtanDown ^ 2) 1 5 = q11EdgeS005G008082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G008082P01AtanDown = N3.frac (-44595538827) (549755813888) := by simp only [q11EdgeS005G008082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44595538827 : Int) * (-44595538827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1988762083270464535929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G008082P01AtanDown * q11EdgeS005G008082P01AtanDown) = N3.frac (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P01AtanDown ^ 2) = (q11EdgeS005G008082P01AtanDown * q11EdgeS005G008082P01AtanDown) := pow_two q11EdgeS005G008082P01AtanDown
  have hBridge8 : (q11EdgeS005G008082P01AtanDown ^ 2) = N3.frac (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P01AtanDown ^ 2)) = N3.frac (-1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P01AtanH1 = N3.frac (457100114355194157607893339054627213143837758892780451154606651067062948333849283775866964936367) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f083fe1710e8c83e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P01AtanH2 = N3.frac (302256767096261173359909853173085974984007367775066204493982372572034099) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_494bfb7c35a7c02c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-1988762083270464535929 : Int) * (302256767096261173359909853173085974984007367775066204493982372572034099 : Int) * (((55 * 2 ^ 312 : Nat) : Int) : Int) = (-601116797812955968887368543412499659279013610760555796234356454497356958945069797709598642971 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P01AtanDown ^ 2)) * q11EdgeS005G008082P01AtanH2) = N3.frac (-601116797812955968887368543412499659279013610760555796234356454497356958945069797709598642971) (((55 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 312 : Nat) : Int) + (-601116797812955968887368543412499659279013610760555796234356454497356958945069797709598642971 : Int) * 3) * (((165 * 2 ^ 312 : Nat) : Int) : Int) = (457100114355194157607893339054627213143837758892780451154606651067062948333849283775866964936367 : Int) * 3 * ((55 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G008082P01AtanDown ^ 2)) * q11EdgeS005G008082P01AtanH2)) = N3.frac (457100114355194157607893339054627213143837758892780451154606651067062948333849283775866964936367) (((165 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (457100114355194157607893339054627213143837758892780451154606651067062948333849283775866964936367 : Int) * ((165 * 2 ^ 312 : Nat) : Int) = (457100114355194157607893339054627213143837758892780451154606651067062948333849283775866964936367 : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G008082P01AtanDown ^ 2)) * q11EdgeS005G008082P01AtanH2)) = q11EdgeS005G008082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P01AtanDown ^ 2) 1 4 q11EdgeS005G008082P01AtanH2 q11EdgeS005G008082P01AtanH1 q11EdgeS005G008082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4e373bf5e6be0ed2 : q11EdgeS005G008082P01AtanH0 = N3.frac (138392040686079165658870262928129448385915627645114138780416353270941007228359535520848785103656101027341458120656582339) (((55 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G008082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P01AtanH0_exact : hsum (-q11EdgeS005G008082P01AtanDown ^ 2) 0 6 = q11EdgeS005G008082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G008082P01AtanDown = N3.frac (-44595538827) (549755813888) := by simp only [q11EdgeS005G008082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44595538827 : Int) * (-44595538827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1988762083270464535929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G008082P01AtanDown * q11EdgeS005G008082P01AtanDown) = N3.frac (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P01AtanDown ^ 2) = (q11EdgeS005G008082P01AtanDown * q11EdgeS005G008082P01AtanDown) := pow_two q11EdgeS005G008082P01AtanDown
  have hBridge8 : (q11EdgeS005G008082P01AtanDown ^ 2) = N3.frac (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P01AtanDown ^ 2)) = N3.frac (-1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P01AtanH0 = N3.frac (138392040686079165658870262928129448385915627645114138780416353270941007228359535520848785103656101027341458120656582339) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4e373bf5e6be0ed2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P01AtanH1 = N3.frac (457100114355194157607893339054627213143837758892780451154606651067062948333849283775866964936367) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f083fe1710e8c83e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-1988762083270464535929 : Int) * (457100114355194157607893339054627213143837758892780451154606651067062948333849283775866964936367 : Int) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (-303021125229401168351958224376072207965054586924233490761639512003933407310645831329432113538802028297872405223409981 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P01AtanDown ^ 2)) * q11EdgeS005G008082P01AtanH1) = N3.frac (-303021125229401168351958224376072207965054586924233490761639512003933407310645831329432113538802028297872405223409981) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 390 : Nat) : Int) + (-303021125229401168351958224376072207965054586924233490761639512003933407310645831329432113538802028297872405223409981 : Int) * 1) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (138392040686079165658870262928129448385915627645114138780416353270941007228359535520848785103656101027341458120656582339 : Int) * 1 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G008082P01AtanDown ^ 2)) * q11EdgeS005G008082P01AtanH1)) = N3.frac (138392040686079165658870262928129448385915627645114138780416353270941007228359535520848785103656101027341458120656582339) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (138392040686079165658870262928129448385915627645114138780416353270941007228359535520848785103656101027341458120656582339 : Int) * ((55 * 2 ^ 390 : Nat) : Int) = (138392040686079165658870262928129448385915627645114138780416353270941007228359535520848785103656101027341458120656582339 : Int) * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G008082P01AtanDown ^ 2)) * q11EdgeS005G008082P01AtanH1)) = q11EdgeS005G008082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P01AtanDown ^ 2) 0 5 q11EdgeS005G008082P01AtanH1 q11EdgeS005G008082P01AtanH0 q11EdgeS005G008082P01AtanH1_exact hBridge33
theorem q11EdgeS005G008082P01AtanP0_exact : (q11EdgeS005G008082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G008082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G008082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G008082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_04542d83754a36ba : q11EdgeS005G008082P01AtanP1 = N3.frac (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G008082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P01AtanP1_exact : (q11EdgeS005G008082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G008082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G008082P01AtanP1 = N3.frac (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_04542d83754a36ba
  have hBridge2 : q11EdgeS005G008082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P01AtanDown = N3.frac (-44595538827) (549755813888) := by simp only [q11EdgeS005G008082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44595538827 : Int) * (-44595538827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1988762083270464535929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G008082P01AtanDown * q11EdgeS005G008082P01AtanDown) = N3.frac (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P01AtanDown ^ 2) = (q11EdgeS005G008082P01AtanDown * q11EdgeS005G008082P01AtanDown) := pow_two q11EdgeS005G008082P01AtanDown
  have hBridge10 : (q11EdgeS005G008082P01AtanDown ^ 2) = N3.frac (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1988762083270464535929 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1988762083270464535929 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P01AtanP0 * (q11EdgeS005G008082P01AtanDown ^ 2)) = N3.frac (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1988762083270464535929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1988762083270464535929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P01AtanP0 * (q11EdgeS005G008082P01AtanDown ^ 2)) = q11EdgeS005G008082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P01AtanDown ^ 2) 0 q11EdgeS005G008082P01AtanP0 q11EdgeS005G008082P01AtanP1 q11EdgeS005G008082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a8917e3005293260 : q11EdgeS005G008082P01AtanP2 = N3.frac (3955174623854278116776723825409289331893041) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G008082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P01AtanP2_exact : (q11EdgeS005G008082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G008082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G008082P01AtanP2 = N3.frac (3955174623854278116776723825409289331893041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a8917e3005293260
  have hBridge2 : q11EdgeS005G008082P01AtanP1 = N3.frac (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_04542d83754a36ba
  have hBridge3 : q11EdgeS005G008082P01AtanDown = N3.frac (-44595538827) (549755813888) := by simp only [q11EdgeS005G008082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44595538827 : Int) * (-44595538827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1988762083270464535929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G008082P01AtanDown * q11EdgeS005G008082P01AtanDown) = N3.frac (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P01AtanDown ^ 2) = (q11EdgeS005G008082P01AtanDown * q11EdgeS005G008082P01AtanDown) := pow_two q11EdgeS005G008082P01AtanDown
  have hBridge10 : (q11EdgeS005G008082P01AtanDown ^ 2) = N3.frac (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1988762083270464535929 : Int) * (1988762083270464535929 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3955174623854278116776723825409289331893041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P01AtanP1 * (q11EdgeS005G008082P01AtanDown ^ 2)) = N3.frac (3955174623854278116776723825409289331893041) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3955174623854278116776723825409289331893041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3955174623854278116776723825409289331893041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P01AtanP1 * (q11EdgeS005G008082P01AtanDown ^ 2)) = q11EdgeS005G008082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P01AtanDown ^ 2) 1 q11EdgeS005G008082P01AtanP1 q11EdgeS005G008082P01AtanP2 q11EdgeS005G008082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cf4286c9b8ed8836 : q11EdgeS005G008082P01AtanP3 = N3.frac (7865901324634910105141098985112023257993603610000544793129570089) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G008082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P01AtanP3_exact : (q11EdgeS005G008082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G008082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G008082P01AtanP3 = N3.frac (7865901324634910105141098985112023257993603610000544793129570089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cf4286c9b8ed8836
  have hBridge2 : q11EdgeS005G008082P01AtanP2 = N3.frac (3955174623854278116776723825409289331893041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a8917e3005293260
  have hBridge3 : q11EdgeS005G008082P01AtanDown = N3.frac (-44595538827) (549755813888) := by simp only [q11EdgeS005G008082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44595538827 : Int) * (-44595538827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1988762083270464535929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G008082P01AtanDown * q11EdgeS005G008082P01AtanDown) = N3.frac (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P01AtanDown ^ 2) = (q11EdgeS005G008082P01AtanDown * q11EdgeS005G008082P01AtanDown) := pow_two q11EdgeS005G008082P01AtanDown
  have hBridge10 : (q11EdgeS005G008082P01AtanDown ^ 2) = N3.frac (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3955174623854278116776723825409289331893041 : Int) * (1988762083270464535929 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (7865901324634910105141098985112023257993603610000544793129570089 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P01AtanP2 * (q11EdgeS005G008082P01AtanDown ^ 2)) = N3.frac (7865901324634910105141098985112023257993603610000544793129570089) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7865901324634910105141098985112023257993603610000544793129570089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (7865901324634910105141098985112023257993603610000544793129570089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P01AtanP2 * (q11EdgeS005G008082P01AtanDown ^ 2)) = q11EdgeS005G008082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P01AtanDown ^ 2) 2 q11EdgeS005G008082P01AtanP2 q11EdgeS005G008082P01AtanP3 q11EdgeS005G008082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ad8a46b2d6e252a0 : q11EdgeS005G008082P01AtanP4 = N3.frac (15643406305180830386648848363480193296985181766652497733948344350005101868688664227681) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G008082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P01AtanP4_exact : (q11EdgeS005G008082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G008082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G008082P01AtanP4 = N3.frac (15643406305180830386648848363480193296985181766652497733948344350005101868688664227681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ad8a46b2d6e252a0
  have hBridge2 : q11EdgeS005G008082P01AtanP3 = N3.frac (7865901324634910105141098985112023257993603610000544793129570089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cf4286c9b8ed8836
  have hBridge3 : q11EdgeS005G008082P01AtanDown = N3.frac (-44595538827) (549755813888) := by simp only [q11EdgeS005G008082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44595538827 : Int) * (-44595538827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1988762083270464535929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G008082P01AtanDown * q11EdgeS005G008082P01AtanDown) = N3.frac (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P01AtanDown ^ 2) = (q11EdgeS005G008082P01AtanDown * q11EdgeS005G008082P01AtanDown) := pow_two q11EdgeS005G008082P01AtanDown
  have hBridge10 : (q11EdgeS005G008082P01AtanDown ^ 2) = N3.frac (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7865901324634910105141098985112023257993603610000544793129570089 : Int) * (1988762083270464535929 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (15643406305180830386648848363480193296985181766652497733948344350005101868688664227681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P01AtanP3 * (q11EdgeS005G008082P01AtanDown ^ 2)) = N3.frac (15643406305180830386648848363480193296985181766652497733948344350005101868688664227681) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15643406305180830386648848363480193296985181766652497733948344350005101868688664227681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (15643406305180830386648848363480193296985181766652497733948344350005101868688664227681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P01AtanP3 * (q11EdgeS005G008082P01AtanDown ^ 2)) = q11EdgeS005G008082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P01AtanDown ^ 2) 3 q11EdgeS005G008082P01AtanP3 q11EdgeS005G008082P01AtanP4 q11EdgeS005G008082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3dfcdad656180e2d : q11EdgeS005G008082P01AtanP5 = N3.frac (31111013312937748558100984899857852760665849301833754991827269291338490516482479373627702085645644860850649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G008082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P01AtanP5_exact : (q11EdgeS005G008082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G008082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G008082P01AtanP5 = N3.frac (31111013312937748558100984899857852760665849301833754991827269291338490516482479373627702085645644860850649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3dfcdad656180e2d
  have hBridge2 : q11EdgeS005G008082P01AtanP4 = N3.frac (15643406305180830386648848363480193296985181766652497733948344350005101868688664227681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ad8a46b2d6e252a0
  have hBridge3 : q11EdgeS005G008082P01AtanDown = N3.frac (-44595538827) (549755813888) := by simp only [q11EdgeS005G008082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44595538827 : Int) * (-44595538827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1988762083270464535929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G008082P01AtanDown * q11EdgeS005G008082P01AtanDown) = N3.frac (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P01AtanDown ^ 2) = (q11EdgeS005G008082P01AtanDown * q11EdgeS005G008082P01AtanDown) := pow_two q11EdgeS005G008082P01AtanDown
  have hBridge10 : (q11EdgeS005G008082P01AtanDown ^ 2) = N3.frac (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15643406305180830386648848363480193296985181766652497733948344350005101868688664227681 : Int) * (1988762083270464535929 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (31111013312937748558100984899857852760665849301833754991827269291338490516482479373627702085645644860850649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P01AtanP4 * (q11EdgeS005G008082P01AtanDown ^ 2)) = N3.frac (31111013312937748558100984899857852760665849301833754991827269291338490516482479373627702085645644860850649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31111013312937748558100984899857852760665849301833754991827269291338490516482479373627702085645644860850649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (31111013312937748558100984899857852760665849301833754991827269291338490516482479373627702085645644860850649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P01AtanP4 * (q11EdgeS005G008082P01AtanDown ^ 2)) = q11EdgeS005G008082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P01AtanDown ^ 2) 4 q11EdgeS005G008082P01AtanP4 q11EdgeS005G008082P01AtanP5 q11EdgeS005G008082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d9977c2660cd9eac : q11EdgeS005G008082P01AtanP6 = N3.frac (61872403648893233449703810269225721434667005609458894733717163244616319834244619048896165375599608119156396606771781561963467921) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G008082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P01AtanP6_exact : (q11EdgeS005G008082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G008082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G008082P01AtanP6 = N3.frac (61872403648893233449703810269225721434667005609458894733717163244616319834244619048896165375599608119156396606771781561963467921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d9977c2660cd9eac
  have hBridge2 : q11EdgeS005G008082P01AtanP5 = N3.frac (31111013312937748558100984899857852760665849301833754991827269291338490516482479373627702085645644860850649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3dfcdad656180e2d
  have hBridge3 : q11EdgeS005G008082P01AtanDown = N3.frac (-44595538827) (549755813888) := by simp only [q11EdgeS005G008082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44595538827 : Int) * (-44595538827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1988762083270464535929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G008082P01AtanDown * q11EdgeS005G008082P01AtanDown) = N3.frac (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P01AtanDown ^ 2) = (q11EdgeS005G008082P01AtanDown * q11EdgeS005G008082P01AtanDown) := pow_two q11EdgeS005G008082P01AtanDown
  have hBridge10 : (q11EdgeS005G008082P01AtanDown ^ 2) = N3.frac (1988762083270464535929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31111013312937748558100984899857852760665849301833754991827269291338490516482479373627702085645644860850649 : Int) * (1988762083270464535929 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (61872403648893233449703810269225721434667005609458894733717163244616319834244619048896165375599608119156396606771781561963467921 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P01AtanP5 * (q11EdgeS005G008082P01AtanDown ^ 2)) = N3.frac (61872403648893233449703810269225721434667005609458894733717163244616319834244619048896165375599608119156396606771781561963467921) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61872403648893233449703810269225721434667005609458894733717163244616319834244619048896165375599608119156396606771781561963467921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (61872403648893233449703810269225721434667005609458894733717163244616319834244619048896165375599608119156396606771781561963467921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P01AtanP5 * (q11EdgeS005G008082P01AtanDown ^ 2)) = q11EdgeS005G008082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P01AtanDown ^ 2) 5 q11EdgeS005G008082P01AtanP5 q11EdgeS005G008082P01AtanP6 q11EdgeS005G008082P01AtanP5_exact hBridge19
def q11EdgeS005G008082P01AtanSeries : QI := ⟨((-24248537106455278808391856843343972363509814305223120545866565895297201037698760743345467999360647839989720545263627618868982072793292738599422871229709101 : Rat) / (715 * 2 ^ 507)), ((-24248537106182508225667440970546393566331498007820289826197290608693923376358180876135806572834454575665144023407360839717519327013419395808675822191232211 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS005G008082P01AtanShifted : QI := ⟨((16072462171966819387936292632366576947240328133471674495021062085237876076638645345124121503823535811854096712036463913085665084384297542753561570237268098900796762426979 : Rat) / (68187713623046875 * 2 ^ 507)), ((16072462171992832817866407052421225699559847502449840368937701638942818679833272219401028432036001964005919126501980339898210087809059089888867986973637834730363777773981 : Rat) / (68187713623046875 * 2 ^ 507))⟩
def q11EdgeS005G008082P01AtanPositive : QI := ⟨((16072462171966819387936292632366576947240328133471674495021062085237876076638645345124121503823535811854096712036463913085665084384297542753561570237268098900796762426979 : Rat) / (68187713623046875 * 2 ^ 507)), ((16072462171992832817866407052421225699559847502449840368937701638942818679833272219401028432036001964005919126501980339898210087809059089888867986973637834730363777773981 : Rat) / (68187713623046875 * 2 ^ 507))⟩
def q11EdgeS005G008082P01AtanValue : QI := ⟨((154635184679 : Rat) / 274877906944), ((309270369359 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_90320c460c966ee2 : q11EdgeS005G008082P01AtanSeries.lo = N3.frac (-24248537106455278808391856843343972363509814305223120545866565895297201037698760743345467999360647839989720545263627618868982072793292738599422871229709101) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G008082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8c5f1747b2e78000 : q11EdgeS005G008082P01AtanSeries.hi = N3.frac (-24248537106182508225667440970546393566331498007820289826197290608693923376358180876135806572834454575665144023407360839717519327013419395808675822191232211) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G008082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P01AtanSeries_exact : atser q11EdgeS005G008082P01AtanRatio = q11EdgeS005G008082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G008082P01AtanRatio q11EdgeS005G008082P01AtanDown q11EdgeS005G008082P01AtanUp q11EdgeS005G008082P01AtanH0 q11EdgeS005G008082P01AtanP6 q11EdgeS005G008082P01AtanSeries
    q11EdgeS005G008082P01AtanDown_exact q11EdgeS005G008082P01AtanUp_exact q11EdgeS005G008082P01AtanH0_exact q11EdgeS005G008082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P01AtanDown = N3.frac (-44595538827) (549755813888) := by simp only [q11EdgeS005G008082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G008082P01AtanUp = N3.frac (-89191077653) (1099511627776) := by simp only [q11EdgeS005G008082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G008082P01AtanH0 = N3.frac (138392040686079165658870262928129448385915627645114138780416353270941007228359535520848785103656101027341458120656582339) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4e373bf5e6be0ed2
  have hBridge7 : q11EdgeS005G008082P01AtanP6 = N3.frac (61872403648893233449703810269225721434667005609458894733717163244616319834244619048896165375599608119156396606771781561963467921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d9977c2660cd9eac
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-44595538827 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G008082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (-44595538827 : Int) * (138392040686079165658870262928129448385915627645114138780416353270941007228359535520848785103656101027341458120656582339 : Int) * (((55 * 2 ^ 429 : Nat) : Int) : Int) = (-6171667623763807150535913847367095525976192852593762152828723909519998138678795321835697664085874873020240584206535068431996976353 : Int) * 549755813888 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G008082P01AtanDown * q11EdgeS005G008082P01AtanH0) = N3.frac (-6171667623763807150535913847367095525976192852593762152828723909519998138678795321835697664085874873020240584206535068431996976353) (((55 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G008082P01AtanDown) = N3.frac (44595538827) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-44595538827) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (44595538827 : Int) * (61872403648893233449703810269225721434667005609458894733717163244616319834244619048896165375599608119156396606771781561963467921 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2759233179244034667883841422511096983466778592472450938557989579511584389885906113010872754498965362283823527362702035774504540026524468667 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G008082P01AtanDown) * q11EdgeS005G008082P01AtanP6) = N3.frac (2759233179244034667883841422511096983466778592472450938557989579511584389885906113010872754498965362283823527362702035774504540026524468667) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2759233179244034667883841422511096983466778592472450938557989579511584389885906113010872754498965362283823527362702035774504540026524468667 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2759233179244034667883841422511096983466778592472450938557989579511584389885906113010872754498965362283823527362702035774504540026524468667 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G008082P01AtanDown) * q11EdgeS005G008082P01AtanP6) / (13 : Rat)) = N3.frac (2759233179244034667883841422511096983466778592472450938557989579511584389885906113010872754498965362283823527362702035774504540026524468667) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt33 : ((-6171667623763807150535913847367095525976192852593762152828723909519998138678795321835697664085874873020240584206535068431996976353 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2759233179244034667883841422511096983466778592472450938557989579511584389885906113010872754498965362283823527362702035774504540026524468667 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (-24248537106455278808391856843343972363509814305223120545866565895297201037698760743345467999360647839989720545263627618868982072793292738599422871229709101 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G008082P01AtanDown * q11EdgeS005G008082P01AtanH0) - (((-q11EdgeS005G008082P01AtanDown) * q11EdgeS005G008082P01AtanP6) / (13 : Rat))) = N3.frac (-24248537106455278808391856843343972363509814305223120545866565895297201037698760743345467999360647839989720545263627618868982072793292738599422871229709101) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt38 : ((-6171667623763807150535913847367095525976192852593762152828723909519998138678795321835697664085874873020240584206535068431996976353 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2759233179244034667883841422511096983466778592472450938557989579511584389885906113010872754498965362283823527362702035774504540026524468667 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (-24248537106454975292742139999530505140953338084554939200221393925693959658845014469062580549688216643986725659073776398280972175569357543100019953538155731 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G008082P01AtanDown * q11EdgeS005G008082P01AtanH0) + (((-q11EdgeS005G008082P01AtanDown) * q11EdgeS005G008082P01AtanP6) / (13 : Rat))) = N3.frac (-24248537106454975292742139999530505140953338084554939200221393925693959658845014469062580549688216643986725659073776398280972175569357543100019953538155731) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-89191077653 : Int) * 549755813888 - (-44595538827 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G008082P01AtanUp - q11EdgeS005G008082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt48 : ((-24248537106454975292742139999530505140953338084554939200221393925693959658845014469062580549688216643986725659073776398280972175569357543100019953538155731 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 507 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (-24248537106182508225667440970546393566331498007820289826197290608693923376358180876135806572834454575665144023407360839717519327013419395808675822191232211 : Int) * ((715 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G008082P01AtanDown * q11EdgeS005G008082P01AtanH0) + (((-q11EdgeS005G008082P01AtanDown) * q11EdgeS005G008082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G008082P01AtanUp - q11EdgeS005G008082P01AtanDown)) = N3.frac (-24248537106182508225667440970546393566331498007820289826197290608693923376358180876135806572834454575665144023407360839717519327013419395808675822191232211) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G008082P01AtanSeries.lo = N3.frac (-24248537106455278808391856843343972363509814305223120545866565895297201037698760743345467999360647839989720545263627618868982072793292738599422871229709101) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_90320c460c966ee2
  have hBridge53 : q11EdgeS005G008082P01AtanSeries.hi = N3.frac (-24248537106182508225667440970546393566331498007820289826197290608693923376358180876135806572834454575665144023407360839717519327013419395808675822191232211) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c5f1747b2e78000
  have hInt54 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt56 : (-24248537106455278808391856843343972363509814305223120545866565895297201037698760743345467999360647839989720545263627618868982072793292738599422871229709101 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (-24248537106455278808391856843343972363509814305223120545866565895297201037698760743345467999360647839989720545263627618868982072793292738599422871229709101 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G008082P01AtanDown * q11EdgeS005G008082P01AtanH0) - (((-q11EdgeS005G008082P01AtanDown) * q11EdgeS005G008082P01AtanP6) / (13 : Rat))) = q11EdgeS005G008082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt60 : (-24248537106182508225667440970546393566331498007820289826197290608693923376358180876135806572834454575665144023407360839717519327013419395808675822191232211 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (-24248537106182508225667440970546393566331498007820289826197290608693923376358180876135806572834454575665144023407360839717519327013419395808675822191232211 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G008082P01AtanDown * q11EdgeS005G008082P01AtanH0) + (((-q11EdgeS005G008082P01AtanDown) * q11EdgeS005G008082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G008082P01AtanUp - q11EdgeS005G008082P01AtanDown)) = q11EdgeS005G008082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c23987b17ab98c6d : q11EdgeS005G008082P01AtanShifted.lo = N3.frac (16072462171966819387936292632366576947240328133471674495021062085237876076638645345124121503823535811854096712036463913085665084384297542753561570237268098900796762426979) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G008082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e7adf2f574e99ca1 : q11EdgeS005G008082P01AtanShifted.hi = N3.frac (16072462171992832817866407052421225699559847502449840368937701638942818679833272219401028432036001964005919126501980339898210087809059089888867986973637834730363777773981) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G008082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P01AtanShifted_exact : atanS q11EdgeS005G008082P01AtanReduced = q11EdgeS005G008082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G008082P01AtanReduced q11EdgeS005G008082P01AtanRatio q11EdgeS005G008082P01AtanIndex q11EdgeS005G008082P01AtanSeries q11EdgeS005G008082P01AtanShifted
    q11EdgeS005G008082P01AtanIndex_exact q11EdgeS005G008082P01AtanRatio_exact q11EdgeS005G008082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G008082P01AtanSeries.lo = N3.frac (-24248537106455278808391856843343972363509814305223120545866565895297201037698760743345467999360647839989720545263627618868982072793292738599422871229709101) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_90320c460c966ee2
  have hBridge9 : q11EdgeS005G008082P01AtanSeries.hi = N3.frac (-24248537106182508225667440970546393566331498007820289826197290608693923376358180876135806572834454575665144023407360839717519327013419395808675822191232211) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c5f1747b2e78000
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((643501108793284386802 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (-24248537106455278808391856843343972363509814305223120545866565895297201037698760743345467999360647839989720545263627618868982072793292738599422871229709101 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) = (16072462171966819387936292632366576947240328133471674495021062085237876076638645345124121503823535811854096712036463913085665084384297542753561570237268098900796762426979 : Int) * 1000000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G008082P01AtanSeries.lo) = N3.frac (16072462171966819387936292632366576947240328133471674495021062085237876076638645345124121503823535811854096712036463913085665084384297542753561570237268098900796762426979) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((643501108793284386803 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (-24248537106182508225667440970546393566331498007820289826197290608693923376358180876135806572834454575665144023407360839717519327013419395808675822191232211 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) = (16072462171992832817866407052421225699559847502449840368937701638942818679833272219401028432036001964005919126501980339898210087809059089888867986973637834730363777773981 : Int) * 1000000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G008082P01AtanSeries.hi) = N3.frac (16072462171992832817866407052421225699559847502449840368937701638942818679833272219401028432036001964005919126501980339898210087809059089888867986973637834730363777773981) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G008082P01AtanShifted.lo = N3.frac (16072462171966819387936292632366576947240328133471674495021062085237876076638645345124121503823535811854096712036463913085665084384297542753561570237268098900796762426979) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c23987b17ab98c6d
  have hBridge21 : q11EdgeS005G008082P01AtanShifted.hi = N3.frac (16072462171992832817866407052421225699559847502449840368937701638942818679833272219401028432036001964005919126501980339898210087809059089888867986973637834730363777773981) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e7adf2f574e99ca1
  have hInt22 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (16072462171966819387936292632366576947240328133471674495021062085237876076638645345124121503823535811854096712036463913085665084384297542753561570237268098900796762426979 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) = (16072462171966819387936292632366576947240328133471674495021062085237876076638645345124121503823535811854096712036463913085665084384297542753561570237268098900796762426979 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G008082P01AtanSeries.lo) = q11EdgeS005G008082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (16072462171992832817866407052421225699559847502449840368937701638942818679833272219401028432036001964005919126501980339898210087809059089888867986973637834730363777773981 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) = (16072462171992832817866407052421225699559847502449840368937701638942818679833272219401028432036001964005919126501980339898210087809059089888867986973637834730363777773981 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G008082P01AtanSeries.hi) = q11EdgeS005G008082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G008082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_76a4d1fc8b1e4198 : q11EdgeS005G008082P01AtanPositive.lo = N3.frac (16072462171966819387936292632366576947240328133471674495021062085237876076638645345124121503823535811854096712036463913085665084384297542753561570237268098900796762426979) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G008082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_133cee55f4024eea : q11EdgeS005G008082P01AtanPositive.hi = N3.frac (16072462171992832817866407052421225699559847502449840368937701638942818679833272219401028432036001964005919126501980339898210087809059089888867986973637834730363777773981) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G008082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P01AtanPositive_exact : atanP q11EdgeS005G008082P01AtanMagnitude = q11EdgeS005G008082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G008082P01AtanMagnitude q11EdgeS005G008082P01AtanReduced q11EdgeS005G008082P01AtanShifted q11EdgeS005G008082P01AtanPositive
    q11EdgeS005G008082P01AtanReduced_exact q11EdgeS005G008082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P01AtanMagnitude = N3.frac (924858344557657961783) (1466816410787500000000) := by simp only [q11EdgeS005G008082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1466816410787500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (924858344557657961783 : Int) * 1 ≤ (1 : Int) * 1466816410787500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G008082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082P01AtanShifted.lo = N3.frac (16072462171966819387936292632366576947240328133471674495021062085237876076638645345124121503823535811854096712036463913085665084384297542753561570237268098900796762426979) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c23987b17ab98c6d
  have hBridge10 : q11EdgeS005G008082P01AtanShifted.hi = N3.frac (16072462171992832817866407052421225699559847502449840368937701638942818679833272219401028432036001964005919126501980339898210087809059089888867986973637834730363777773981) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e7adf2f574e99ca1
  have hBridge11 : q11EdgeS005G008082P01AtanPositive.lo = N3.frac (16072462171966819387936292632366576947240328133471674495021062085237876076638645345124121503823535811854096712036463913085665084384297542753561570237268098900796762426979) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_76a4d1fc8b1e4198
  have hBridge12 : q11EdgeS005G008082P01AtanPositive.hi = N3.frac (16072462171992832817866407052421225699559847502449840368937701638942818679833272219401028432036001964005919126501980339898210087809059089888867986973637834730363777773981) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_133cee55f4024eea
  have hInt13 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt14 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt15 : (16072462171966819387936292632366576947240328133471674495021062085237876076638645345124121503823535811854096712036463913085665084384297542753561570237268098900796762426979 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) = (16072462171966819387936292632366576947240328133471674495021062085237876076638645345124121503823535811854096712036463913085665084384297542753561570237268098900796762426979 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G008082P01AtanShifted.lo = q11EdgeS005G008082P01AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt19 : (16072462171992832817866407052421225699559847502449840368937701638942818679833272219401028432036001964005919126501980339898210087809059089888867986973637834730363777773981 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) = (16072462171992832817866407052421225699559847502449840368937701638942818679833272219401028432036001964005919126501980339898210087809059089888867986973637834730363777773981 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G008082P01AtanShifted.hi = q11EdgeS005G008082P01AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G008082P01AtanValue_exact : atanI q11EdgeS005G008082P01AtanArgument = q11EdgeS005G008082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G008082P01AtanArgument q11EdgeS005G008082P01AtanMagnitude q11EdgeS005G008082P01AtanPositive q11EdgeS005G008082P01AtanValue
    q11EdgeS005G008082P01AtanMagnitude_exact q11EdgeS005G008082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P01AtanArgument = N3.frac (924858344557657961783) (1466816410787500000000) := by simp only [q11EdgeS005G008082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1466816410787500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1466816410787500000000 ≤ (924858344557657961783 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G008082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082P01AtanPositive.lo = N3.frac (16072462171966819387936292632366576947240328133471674495021062085237876076638645345124121503823535811854096712036463913085665084384297542753561570237268098900796762426979) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_76a4d1fc8b1e4198
  have hBridge10 : q11EdgeS005G008082P01AtanPositive.hi = N3.frac (16072462171992832817866407052421225699559847502449840368937701638942818679833272219401028432036001964005919126501980339898210087809059089888867986973637834730363777773981) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_133cee55f4024eea
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (618540738716 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) ≤ (16072462171966819387936292632366576947240328133471674495021062085237876076638645345124121503823535811854096712036463913085665084384297542753561570237268098900796762426979 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16414149081467866495607214401712995090153945558279918997513944346995843525260927995898673643175080732088036056386821553240494677025581797331280407300004599438436628168704 rfl
  have hInt13 : (16072462171966819387936292632366576947240328133471674495021062085237876076638645345124121503823535811854096712036463913085665084384297542753561570237268098900796762426979 : Int) * 1099511627776 < ((618540738716 : Int)+1) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12156093651024094405997163445354062940057224643389896975149060147495558628417566959442367812061997787966700017236291859498645196391264589791887283451995400561563371831295 rfl
  have hBridge14 : (rdn q11EdgeS005G008082P01AtanPositive.lo) = N3.frac (618540738716) 1099511627776 := root129_rdn_cert (618540738716 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((618540738718 : Int)-1) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) < (16072462171992832817866407052421225699559847502449840368937701638942818679833272219401028432036001964005919126501980339898210087809059089888867986973637834730363777773981 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16445975035472929510219905093408134103086293189628039250838553107679493644739272645898269115691550225895795447892236073316418239001643396551810419498343352898579129696255 rfl
  have hInt17 : (16072462171992832817866407052421225699559847502449840368937701638942818679833272219401028432036001964005919126501980339898210087809059089888867986973637834730363777773981 : Int) * 1099511627776 ≤ (618540738718 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12124267697019031391384472753658923927124877012041776721824451386811908508939222309442772339545528294158940625730877339422721634415202990571357271253656647101420870303744 rfl
  have hBridge18 : (rup q11EdgeS005G008082P01AtanPositive.hi) = N3.frac (618540738718) 1099511627776 := root129_rup_cert (618540738718 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G008082P01AtanValue.lo = N3.frac (154635184679) (274877906944) := by simp only [q11EdgeS005G008082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G008082P01AtanValue.hi = N3.frac (309270369359) (549755813888) := by simp only [q11EdgeS005G008082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (618540738716 : Int) * 274877906944 = (154635184679 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G008082P01AtanPositive.lo) = q11EdgeS005G008082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (618540738718 : Int) * 549755813888 = (309270369359 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G008082P01AtanPositive.hi) = q11EdgeS005G008082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G008082P01 : EV := ⟨⟨((19311032393 : Rat) / 137438953472), ((38622064787 : Rat) / 274877906944)⟩, ⟨((665130003733 : Rat) / 2199023255552), ((665130003735 : Rat) / 2199023255552)⟩, ⟨((154635184679 : Rat) / 274877906944), ((309270369359 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G008082P01AtU_exact : edge q11EdgeS005G008082P01U q11EdgeS005G008082Y = q11EdgeS005G008082P01 := by
  refine q11Edge082_exact q11EdgeS005G008082P01U q11EdgeS005G008082Y q11EdgeS005G008082P01LogArgument q11EdgeS005G008082P01AtanArgument q11EdgeS005G008082P01LogValue q11EdgeS005G008082P01AtanValue q11EdgeS005G008082P01
    q11EdgeS005G008082P01LogArgument_exact q11EdgeS005G008082P01AtanArgument_exact q11EdgeS005G008082P01LogValue_exact q11EdgeS005G008082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P01U = N3.frac (924858344557657961783) (1281448315769882022500) := by simp only [q11EdgeS005G008082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (1281448315769882022500 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 1281448315769882022500 ≤ (924858344557657961783 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G008082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (512579326307952809 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 512579326307952809 ≤ (586726564315000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G008082P01LogValue.lo = N3.frac (665130003733) (1099511627776) := by simp only [q11EdgeS005G008082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G008082P01LogValue.hi = N3.frac (665130003735) (1099511627776) := by simp only [q11EdgeS005G008082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (665130003733 : Int) * (2199023255552 : Int) = (665130003733 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P01LogValue.lo) = N3.frac (665130003733) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (665130003735 : Int) * (2199023255552 : Int) = (665130003735 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P01LogValue.hi) = N3.frac (665130003735) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G008082P01AtanValue.lo = N3.frac (154635184679) (274877906944) := by simp only [q11EdgeS005G008082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G008082P01AtanValue.hi = N3.frac (309270369359) (549755813888) := by simp only [q11EdgeS005G008082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((665130003733 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1533893251819 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P01LogValue.lo) - (1 : Rat)) = N3.frac (-1533893251819) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1281448315769882022500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2817934647165913266388908113920000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (924858344557657961783 : Int) * (-1533893251819 : Int) * (2817934647165913266388908113920000 : Int) = (-1418633973605483112138081497233277 : Int) * 1281448315769882022500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P01LogValue.lo) - (1 : Rat))) = N3.frac (-1418633973605483112138081497233277) (2817934647165913266388908113920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2201511443098369739366334464 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (586726564315000000 : Int) * (154635184679 : Int) * (2201511443098369739366334464 : Int) = (1417633916076956189529453125 : Int) * 512579326307952809 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G008082Y * q11EdgeS005G008082P01AtanValue.lo) = N3.frac (1417633916076956189529453125) (2201511443098369739366334464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2817934647165913266388908113920000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2201511443098369739366334464 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2817934647165913266388908113920000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-1418633973605483112138081497233277 : Int) * 2201511443098369739366334464 + (1417633916076956189529453125 : Int) * 2817934647165913266388908113920000) * (2817934647165913266388908113920000 : Int) = (395937438973020810459618502766723 : Int) * 2817934647165913266388908113920000 * 2201511443098369739366334464 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P01AtanValue.lo)) = N3.frac (395937438973020810459618502766723) (2817934647165913266388908113920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((665130003735 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1533893251817 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P01LogValue.hi) - (1 : Rat)) = N3.frac (-1533893251817) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1281448315769882022500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2817934647165913266388908113920000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (924858344557657961783 : Int) * (-1533893251817 : Int) * (2817934647165913266388908113920000 : Int) = (-1418633973603633395448966181309711 : Int) * 1281448315769882022500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P01LogValue.hi) - (1 : Rat))) = N3.frac (-1418633973603633395448966181309711) (2817934647165913266388908113920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (4403022886196739478732668928 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (586726564315000000 : Int) * (309270369359 : Int) * (4403022886196739478732668928 : Int) = (2835267832163079981626328125 : Int) * 512579326307952809 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G008082Y * q11EdgeS005G008082P01AtanValue.hi) = N3.frac (2835267832163079981626328125) (4403022886196739478732668928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2817934647165913266388908113920000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (4403022886196739478732668928 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2817934647165913266388908113920000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-1418633973603633395448966181309711 : Int) * 4403022886196739478732668928 + (2835267832163079981626328125 : Int) * 2817934647165913266388908113920000) * (2817934647165913266388908113920000 : Int) = (395937438980737792791883818690289 : Int) * 2817934647165913266388908113920000 * 4403022886196739478732668928 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P01AtanValue.hi)) = N3.frac (395937438980737792791883818690289) (2817934647165913266388908113920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2817934647165913266388908113920000 : Nat) := by decide +kernel
  have hInt79 : (154488259144 : Int) * 2817934647165913266388908113920000 ≤ (395937438973020810459618502766723 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (395937438973020810459618502766723 : Int) * 1099511627776 < ((154488259144 : Int)+1) * 2817934647165913266388908113920000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P01AtanValue.lo))) = N3.frac (154488259144) 1099511627776 := root129_rdn_cert (154488259144 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2817934647165913266388908113920000 : Nat) := by decide +kernel
  have hInt83 : ((154488259148 : Int)-1) * 2817934647165913266388908113920000 < (395937438980737792791883818690289 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (395937438980737792791883818690289 : Int) * 1099511627776 ≤ (154488259148 : Int) * 2817934647165913266388908113920000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P01AtanValue.hi))) = N3.frac (154488259148) 1099511627776 := root129_rup_cert (154488259148 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G008082P01.g.lo = N3.frac (19311032393) (137438953472) := by simp only [q11EdgeS005G008082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (154488259144 : Int) * 137438953472 = (19311032393 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P01AtanValue.lo))) = q11EdgeS005G008082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G008082P01.g.hi = N3.frac (38622064787) (274877906944) := by simp only [q11EdgeS005G008082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (154488259148 : Int) * 274877906944 = (38622064787 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P01AtanValue.hi))) = q11EdgeS005G008082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G008082P01.l.lo = N3.frac (665130003733) (2199023255552) := by simp only [q11EdgeS005G008082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (665130003733 : Int) * 2199023255552 = (665130003733 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P01LogValue.lo) = q11EdgeS005G008082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G008082P01.l.hi = N3.frac (665130003735) (2199023255552) := by simp only [q11EdgeS005G008082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (665130003735 : Int) * 2199023255552 = (665130003735 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P01LogValue.hi) = q11EdgeS005G008082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G008082P01.a.lo = N3.frac (154635184679) (274877906944) := by simp only [q11EdgeS005G008082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (154635184679 : Int) * 274877906944 = (154635184679 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G008082P01AtanValue.lo = q11EdgeS005G008082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G008082P01.a.hi = N3.frac (309270369359) (549755813888) := by simp only [q11EdgeS005G008082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (309270369359 : Int) * 549755813888 = (309270369359 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G008082P01AtanValue.hi = q11EdgeS005G008082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G008082P01_exact : edge (q11EdgeS005G008082X - pinnedEdge 1) q11EdgeS005G008082Y = q11EdgeS005G008082P01 := by
  rw [q11EdgeS005G008082P01U_exact]
  exact q11EdgeS005G008082P01AtU_exact

end Li2Lean.P0.Q11Data
end
