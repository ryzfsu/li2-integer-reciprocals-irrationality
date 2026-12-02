/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G006.Coordinates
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

def q11EdgeS005G006082P00U : Rat := ((9055231653117275726271 : Rat) / 9314763485464078645000)
def q11EdgeS005G006082P00LogArgument : Rat := ((195132476262227904257551699307898390519565441 : Rat) / 86764818790134910858443924638745036025000000)
def q11EdgeS005G006082P00AtanArgument : Rat := ((9055231653117275726271 : Rat) / 10636505815850000000000)
theorem q11EdgeS005G006082P00U_exact : q11EdgeS005G006082X - pinnedEdge 0 = q11EdgeS005G006082P00U := by
  have hBridge1 : q11EdgeS005G006082X = N3.frac (11383922524483295387521) (9314763485464078645000) := by simp only [q11EdgeS005G006082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11383922524483295387521 : Int) * 32 - (8 : Int) * 9314763485464078645000) * (9314763485464078645000 : Int) = (9055231653117275726271 : Int) * 9314763485464078645000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G006082X - pinnedEdge 0) = N3.frac (9055231653117275726271) (9314763485464078645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G006082P00U = N3.frac (9055231653117275726271) (9314763485464078645000) := by simp only [q11EdgeS005G006082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9055231653117275726271 : Int) * 9314763485464078645000 = (9055231653117275726271 : Int) * 9314763485464078645000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G006082X - pinnedEdge 0) = q11EdgeS005G006082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G006082P00LogArgument_exact : q11EdgeS005G006082P00U ^ 2 + q11EdgeS005G006082Y ^ 2 = q11EdgeS005G006082P00LogArgument := by
  have hBridge1 : q11EdgeS005G006082P00U = N3.frac (9055231653117275726271) (9314763485464078645000) := by simp only [q11EdgeS005G006082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9055231653117275726271 : Int) * (9055231653117275726271 : Int) * (86764818790134910858443924638745036025000000 : Int) = (81997220291617030146329199307898390519565441 : Int) * 9314763485464078645000 * 9314763485464078645000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P00U * q11EdgeS005G006082P00U) = N3.frac (81997220291617030146329199307898390519565441) (86764818790134910858443924638745036025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P00U ^ 2) = (q11EdgeS005G006082P00U * q11EdgeS005G006082P00U) := pow_two q11EdgeS005G006082P00U
  have hBridge8 : (q11EdgeS005G006082P00U ^ 2) = N3.frac (81997220291617030146329199307898390519565441) (86764818790134910858443924638745036025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082Y = N3.frac (2127301163170000000) (1862952697092815729) := by simp only [q11EdgeS005G006082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3470592751605396434337756985549801441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2127301163170000000 : Int) * (2127301163170000000 : Int) * (3470592751605396434337756985549801441 : Int) = (4525410238824434964448900000000000000 : Int) * 1862952697092815729 * 1862952697092815729 := by decide +kernel
  have hBridge14 : (q11EdgeS005G006082Y * q11EdgeS005G006082Y) = N3.frac (4525410238824434964448900000000000000) (3470592751605396434337756985549801441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G006082Y ^ 2) = (q11EdgeS005G006082Y * q11EdgeS005G006082Y) := pow_two q11EdgeS005G006082Y
  have hBridge16 : (q11EdgeS005G006082Y ^ 2) = N3.frac (4525410238824434964448900000000000000) (3470592751605396434337756985549801441) := hBridge15.trans hBridge14
  have hInt17 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3470592751605396434337756985549801441 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((81997220291617030146329199307898390519565441 : Int) * 3470592751605396434337756985549801441 + (4525410238824434964448900000000000000 : Int) * 86764818790134910858443924638745036025000000) * (86764818790134910858443924638745036025000000 : Int) = (195132476262227904257551699307898390519565441 : Int) * 86764818790134910858443924638745036025000000 * 3470592751605396434337756985549801441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G006082P00U ^ 2) + (q11EdgeS005G006082Y ^ 2)) = N3.frac (195132476262227904257551699307898390519565441) (86764818790134910858443924638745036025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G006082P00LogArgument = N3.frac (195132476262227904257551699307898390519565441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (195132476262227904257551699307898390519565441 : Int) * 86764818790134910858443924638745036025000000 = (195132476262227904257551699307898390519565441 : Int) * 86764818790134910858443924638745036025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G006082P00U ^ 2) + (q11EdgeS005G006082Y ^ 2)) = q11EdgeS005G006082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G006082P00AtanArgument_exact : q11EdgeS005G006082P00U / q11EdgeS005G006082Y = q11EdgeS005G006082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G006082P00U = N3.frac (9055231653117275726271) (9314763485464078645000) := by simp only [q11EdgeS005G006082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082Y = N3.frac (2127301163170000000) (1862952697092815729) := by simp only [q11EdgeS005G006082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2127301163170000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (9055231653117275726271 : Int) * 1862952697092815729 * (10636505815850000000000 : Int) = (9055231653117275726271 : Int) * 9314763485464078645000 * (2127301163170000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P00U / q11EdgeS005G006082Y) = N3.frac (9055231653117275726271) (10636505815850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G006082P00AtanArgument = N3.frac (9055231653117275726271) (10636505815850000000000) := by simp only [q11EdgeS005G006082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (9055231653117275726271 : Int) * 10636505815850000000000 = (9055231653117275726271 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G006082P00U / q11EdgeS005G006082Y) = q11EdgeS005G006082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G006082P00LogK : Int := 1
def q11EdgeS005G006082P00LogDown : Rat := ((618195339997 : Rat) / 549755813888)
def q11EdgeS005G006082P00LogUp : Rat := ((1236390679995 : Rat) / 1099511627776)
def q11EdgeS005G006082P00LogY : Rat := ((68439526109 : Rat) / 1167951153885)
theorem q11EdgeS005G006082P00LogK_exact : logRed q11EdgeS005G006082P00LogArgument = q11EdgeS005G006082P00LogK := by
  have hBridge1 : q11EdgeS005G006082P00LogArgument = N3.frac (195132476262227904257551699307898390519565441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (86764818790134910858443924638745036025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (29132625945943300907979420179609350425204161 : Int) * 195132476262227904257551699307898390519565441 + (-65518738125913012350639051171908516505452617 : Int) * 86764818790134910858443924638745036025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G006082P00LogArgument.num = (195132476262227904257551699307898390519565441 : Int) ∧ q11EdgeS005G006082P00LogArgument.den = (86764818790134910858443924638745036025000000 : Nat) := N3.canonical hInt2 (29132625945943300907979420179609350425204161) (-65518738125913012350639051171908516505452617) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 195132476262227904257551699307898390519565441 := by decide +kernel
  have hInt6 : (195132476262227904257551699307898390519565441 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 195132476262227904257551699307898390519565441 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 86764818790134910858443924638745036025000000 := by decide +kernel
  have hInt9 : (86764818790134910858443924638745036025000000 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 86764818790134910858443924638745036025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (347059275160539643433775698554980144100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (195132476262227904257551699307898390519565441 : Int) * 1 * (347059275160539643433775698554980144100000000 : Int) = (195132476262227904257551699307898390519565441 : Int) * 86764818790134910858443924638745036025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082P00LogArgument / pow2z (2 : Int)) = N3.frac (195132476262227904257551699307898390519565441) (347059275160539643433775698554980144100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (347059275160539643433775698554980144100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (195132476262227904257551699307898390519565441 : Int) * 3 ≤ (4 : Int) * 347059275160539643433775698554980144100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G006082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (347059275160539643433775698554980144100000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (195132476262227904257551699307898390519565441 : Int) * 3 < (2 : Int) * 347059275160539643433775698554980144100000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G006082P00LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 145 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G006082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G006082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 195132476262227904257551699307898390519565441 : Int) - (Nat.log2 86764818790134910858443924638745036025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G006082P00LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS005G006082P00LogDown_exact : rdn (q11EdgeS005G006082P00LogArgument / pow2z q11EdgeS005G006082P00LogK) = q11EdgeS005G006082P00LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G006082P00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G006082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G006082P00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P00LogArgument = N3.frac (195132476262227904257551699307898390519565441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (173529637580269821716887849277490072050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (195132476262227904257551699307898390519565441 : Int) * 1 * (173529637580269821716887849277490072050000000 : Int) = (195132476262227904257551699307898390519565441 : Int) * 86764818790134910858443924638745036025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P00LogArgument / pow2z q11EdgeS005G006082P00LogK) = N3.frac (195132476262227904257551699307898390519565441) (173529637580269821716887849277490072050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (173529637580269821716887849277490072050000000 : Nat) := by decide +kernel
  have hInt17 : (1236390679994 : Int) * 173529637580269821716887849277490072050000000 ≤ (195132476262227904257551699307898390519565441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (195132476262227904257551699307898390519565441 : Int) * 1099511627776 < ((1236390679994 : Int)+1) * 173529637580269821716887849277490072050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G006082P00LogArgument / pow2z q11EdgeS005G006082P00LogK)) = N3.frac (1236390679994) 1099511627776 := root129_rdn_cert (1236390679994 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G006082P00LogDown = N3.frac (618195339997) (549755813888) := by simp only [q11EdgeS005G006082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1236390679994 : Int) * 549755813888 = (618195339997 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G006082P00LogArgument / pow2z q11EdgeS005G006082P00LogK)) = q11EdgeS005G006082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G006082P00LogUp_exact : rup (q11EdgeS005G006082P00LogArgument / pow2z q11EdgeS005G006082P00LogK) = q11EdgeS005G006082P00LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G006082P00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G006082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G006082P00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P00LogArgument = N3.frac (195132476262227904257551699307898390519565441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (86764818790134910858443924638745036025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (173529637580269821716887849277490072050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (195132476262227904257551699307898390519565441 : Int) * 1 * (173529637580269821716887849277490072050000000 : Int) = (195132476262227904257551699307898390519565441 : Int) * 86764818790134910858443924638745036025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P00LogArgument / pow2z q11EdgeS005G006082P00LogK) = N3.frac (195132476262227904257551699307898390519565441) (173529637580269821716887849277490072050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (173529637580269821716887849277490072050000000 : Nat) := by decide +kernel
  have hInt17 : ((1236390679995 : Int)-1) * 173529637580269821716887849277490072050000000 < (195132476262227904257551699307898390519565441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (195132476262227904257551699307898390519565441 : Int) * 1099511627776 ≤ (1236390679995 : Int) * 173529637580269821716887849277490072050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G006082P00LogArgument / pow2z q11EdgeS005G006082P00LogK)) = N3.frac (1236390679995) 1099511627776 := root129_rup_cert (1236390679995 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G006082P00LogUp = N3.frac (1236390679995) (1099511627776) := by simp only [q11EdgeS005G006082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1236390679995 : Int) * 1099511627776 = (1236390679995 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G006082P00LogArgument / pow2z q11EdgeS005G006082P00LogK)) = q11EdgeS005G006082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G006082P00LogY_exact : logCoordinate q11EdgeS005G006082P00LogDown = q11EdgeS005G006082P00LogY := by
  have hBridge1 : q11EdgeS005G006082P00LogDown = N3.frac (618195339997) (549755813888) := by simp only [q11EdgeS005G006082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((618195339997 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (68439526109 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G006082P00LogDown - (1 : Rat)) = N3.frac (68439526109) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((618195339997 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1167951153885 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G006082P00LogDown + (1 : Rat)) = N3.frac (1167951153885) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1167951153885 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1167951153885 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (68439526109 : Int) * 549755813888 * (1167951153885 : Int) = (68439526109 : Int) * 549755813888 * (1167951153885 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G006082P00LogDown - (1 : Rat)) / (q11EdgeS005G006082P00LogDown + (1 : Rat))) = N3.frac (68439526109) (1167951153885) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G006082P00LogDown = ((q11EdgeS005G006082P00LogDown - (1 : Rat)) / (q11EdgeS005G006082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G006082P00LogDown = N3.frac (68439526109) (1167951153885) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G006082P00LogY = N3.frac (68439526109) (1167951153885) := by simp only [q11EdgeS005G006082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1167951153885 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1167951153885 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (68439526109 : Int) * 1167951153885 = (68439526109 : Int) * 1167951153885 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G006082P00LogDown = q11EdgeS005G006082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G006082P00LogH0 : Rat := ((121370766292487453614041905171931767657257943113319811752769994500355707374485119431811379063969136871655607140237465020244 : Rat) / 121231721199767607891912901784543378669782039523594007836596245336471855988449733270484062764873697328512138380673740234375)
def q11EdgeS005G006082P00LogH1 : Rat := ((29685316152906380434285788075170704995510891572898313109108226794048683846559591488070154846155749 : Rat) / 88872400522742887991356300866985405724453599785265554665599402096406510257932991360358383468359375)
def q11EdgeS005G006082P00LogH2 : Rat := ((13062137857792507574676319317397391897661763310989076845654577008365395104 : Rat) / 65150469666762190667428037675620036501388950495527323597199365762555484375)
def q11EdgeS005G006082P00LogH3 : Rat := ((6841190934367556794872388322738898451950778015309 : Rat) / 47760425878374808783309337006570298224738341449375)
def q11EdgeS005G006082P00LogH4 : Rat := ((557309799817798255209052 : Rat) / 5001736292158110818841825)
def q11EdgeS005G006082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G006082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G006082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G006082P00LogP1 : Rat := ((4683968734024492679881 : Rat) / 1364109897861302950593225)
def q11EdgeS005G006082P00LogP2 : Rat := ((21939563101319008649549549572675753142174161 : Rat) / 1860795813443174368180883259996245385379415900625)
def q11EdgeS005G006082P00LogP3 : Rat := ((102764227604735669370135259429909975670377314473004025605722754841 : Rat) / 2538329987016708727302391078270910513041127941384181438851923341398265625)
def q11EdgeS005G006082P00LogP4 : Rat := ((481344429076758556994216042670181970285635702565179592931212550963176435849958056053921 : Rat) / 3462561059327644986676219514298132690563127264360995636322054627132721178880506156897079875390625)
def q11EdgeS005G006082P00LogP5 : Rat := ((2254602256092406982041744718421929050010110083591648739780160475726838090310670728430180936920219741127863401 : Rat) / 4723313812977958749035567601995196571549949591828337967659593974148254129420119478070807640189884311500472923922353515625)
def q11EdgeS005G006082P00LogP6 : Rat := ((10560486475197916570004283450063867259380708807153801186731754105115508080542236154682269036486973027199381662662525782170188935281 : Rat) / 6443119122988244696112808963120698199131268151663604288696080298891774279814081505292191920506333455359466815708730866656123344869521758056640625)
theorem q11EdgeS005G006082P00LogH6_exact : hsum (q11EdgeS005G006082P00LogY ^ 2) 6 0 = q11EdgeS005G006082P00LogH6 := by
  have hBridge1 : q11EdgeS005G006082P00LogY = N3.frac (68439526109) (1167951153885) := by simp only [q11EdgeS005G006082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1167951153885 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1167951153885 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1364109897861302950593225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68439526109 : Int) * (68439526109 : Int) * (1364109897861302950593225 : Int) = (4683968734024492679881 : Int) * 1167951153885 * 1167951153885 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogY) = N3.frac (4683968734024492679881) (1364109897861302950593225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P00LogY ^ 2) = (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogY) := pow_two q11EdgeS005G006082P00LogY
  have hBridge8 : (q11EdgeS005G006082P00LogY ^ 2) = N3.frac (4683968734024492679881) (1364109897861302950593225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G006082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G006082P00LogH5_exact : hsum (q11EdgeS005G006082P00LogY ^ 2) 5 1 = q11EdgeS005G006082P00LogH5 := by
  have hBridge1 : q11EdgeS005G006082P00LogY = N3.frac (68439526109) (1167951153885) := by simp only [q11EdgeS005G006082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1167951153885 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1167951153885 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1364109897861302950593225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68439526109 : Int) * (68439526109 : Int) * (1364109897861302950593225 : Int) = (4683968734024492679881 : Int) * 1167951153885 * 1167951153885 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogY) = N3.frac (4683968734024492679881) (1364109897861302950593225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P00LogY ^ 2) = (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogY) := pow_two q11EdgeS005G006082P00LogY
  have hBridge8 : (q11EdgeS005G006082P00LogY ^ 2) = N3.frac (4683968734024492679881) (1364109897861302950593225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1364109897861302950593225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4683968734024492679881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1364109897861302950593225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P00LogY ^ 2) * q11EdgeS005G006082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G006082P00LogY ^ 2) * q11EdgeS005G006082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G006082P00LogY ^ 2) * q11EdgeS005G006082P00LogH6)) = q11EdgeS005G006082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P00LogY ^ 2) 5 0 q11EdgeS005G006082P00LogH6 q11EdgeS005G006082P00LogH5 q11EdgeS005G006082P00LogH6_exact hBridge32
theorem q11EdgeS005G006082P00LogH4_exact : hsum (q11EdgeS005G006082P00LogY ^ 2) 4 2 = q11EdgeS005G006082P00LogH4 := by
  have hBridge1 : q11EdgeS005G006082P00LogY = N3.frac (68439526109) (1167951153885) := by simp only [q11EdgeS005G006082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1167951153885 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1167951153885 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1364109897861302950593225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68439526109 : Int) * (68439526109 : Int) * (1364109897861302950593225 : Int) = (4683968734024492679881 : Int) * 1167951153885 * 1167951153885 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogY) = N3.frac (4683968734024492679881) (1364109897861302950593225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P00LogY ^ 2) = (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogY) := pow_two q11EdgeS005G006082P00LogY
  have hBridge8 : (q11EdgeS005G006082P00LogY ^ 2) = N3.frac (4683968734024492679881) (1364109897861302950593225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P00LogH4 = N3.frac (557309799817798255209052) (5001736292158110818841825) := by simp only [q11EdgeS005G006082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1364109897861302950593225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15005208876474332456525475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4683968734024492679881 : Int) * (1 : Int) * (15005208876474332456525475 : Int) = (4683968734024492679881 : Int) * 1364109897861302950593225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P00LogY ^ 2) * q11EdgeS005G006082P00LogH5) = N3.frac (4683968734024492679881) (15005208876474332456525475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15005208876474332456525475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5001736292158110818841825 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15005208876474332456525475 + (4683968734024492679881 : Int) * 9) * (5001736292158110818841825 : Int) = (557309799817798255209052 : Int) * 9 * 15005208876474332456525475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G006082P00LogY ^ 2) * q11EdgeS005G006082P00LogH5)) = N3.frac (557309799817798255209052) (5001736292158110818841825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5001736292158110818841825 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5001736292158110818841825 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (557309799817798255209052 : Int) * 5001736292158110818841825 = (557309799817798255209052 : Int) * 5001736292158110818841825 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G006082P00LogY ^ 2) * q11EdgeS005G006082P00LogH5)) = q11EdgeS005G006082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P00LogY ^ 2) 4 1 q11EdgeS005G006082P00LogH5 q11EdgeS005G006082P00LogH4 q11EdgeS005G006082P00LogH5_exact hBridge32
theorem q11EdgeS005G006082P00LogH3_exact : hsum (q11EdgeS005G006082P00LogY ^ 2) 3 3 = q11EdgeS005G006082P00LogH3 := by
  have hBridge1 : q11EdgeS005G006082P00LogY = N3.frac (68439526109) (1167951153885) := by simp only [q11EdgeS005G006082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1167951153885 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1167951153885 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1364109897861302950593225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68439526109 : Int) * (68439526109 : Int) * (1364109897861302950593225 : Int) = (4683968734024492679881 : Int) * 1167951153885 * 1167951153885 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogY) = N3.frac (4683968734024492679881) (1364109897861302950593225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P00LogY ^ 2) = (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogY) := pow_two q11EdgeS005G006082P00LogY
  have hBridge8 : (q11EdgeS005G006082P00LogY ^ 2) = N3.frac (4683968734024492679881) (1364109897861302950593225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P00LogH3 = N3.frac (6841190934367556794872388322738898451950778015309) (47760425878374808783309337006570298224738341449375) := by simp only [q11EdgeS005G006082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P00LogH4 = N3.frac (557309799817798255209052) (5001736292158110818841825) := by simp only [q11EdgeS005G006082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1364109897861302950593225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5001736292158110818841825 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6822917982624972683329905286652899746391191635625 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4683968734024492679881 : Int) * (557309799817798255209052 : Int) * (6822917982624972683329905286652899746391191635625 : Int) = (2610421677512015934640433726571243651369482812 : Int) * 1364109897861302950593225 * 5001736292158110818841825 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P00LogY ^ 2) * q11EdgeS005G006082P00LogH4) = N3.frac (2610421677512015934640433726571243651369482812) (6822917982624972683329905286652899746391191635625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6822917982624972683329905286652899746391191635625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (47760425878374808783309337006570298224738341449375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6822917982624972683329905286652899746391191635625 + (2610421677512015934640433726571243651369482812 : Int) * 7) * (47760425878374808783309337006570298224738341449375 : Int) = (6841190934367556794872388322738898451950778015309 : Int) * 7 * 6822917982624972683329905286652899746391191635625 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G006082P00LogY ^ 2) * q11EdgeS005G006082P00LogH4)) = N3.frac (6841190934367556794872388322738898451950778015309) (47760425878374808783309337006570298224738341449375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47760425878374808783309337006570298224738341449375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (47760425878374808783309337006570298224738341449375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6841190934367556794872388322738898451950778015309 : Int) * 47760425878374808783309337006570298224738341449375 = (6841190934367556794872388322738898451950778015309 : Int) * 47760425878374808783309337006570298224738341449375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G006082P00LogY ^ 2) * q11EdgeS005G006082P00LogH4)) = q11EdgeS005G006082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P00LogY ^ 2) 3 2 q11EdgeS005G006082P00LogH4 q11EdgeS005G006082P00LogH3 q11EdgeS005G006082P00LogH4_exact hBridge32
theorem q11EdgeS005G006082P00LogH2_exact : hsum (q11EdgeS005G006082P00LogY ^ 2) 2 4 = q11EdgeS005G006082P00LogH2 := by
  have hBridge1 : q11EdgeS005G006082P00LogY = N3.frac (68439526109) (1167951153885) := by simp only [q11EdgeS005G006082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1167951153885 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1167951153885 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1364109897861302950593225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68439526109 : Int) * (68439526109 : Int) * (1364109897861302950593225 : Int) = (4683968734024492679881 : Int) * 1167951153885 * 1167951153885 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogY) = N3.frac (4683968734024492679881) (1364109897861302950593225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P00LogY ^ 2) = (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogY) := pow_two q11EdgeS005G006082P00LogY
  have hBridge8 : (q11EdgeS005G006082P00LogY ^ 2) = N3.frac (4683968734024492679881) (1364109897861302950593225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P00LogH2 = N3.frac (13062137857792507574676319317397391897661763310989076845654577008365395104) (65150469666762190667428037675620036501388950495527323597199365762555484375) := by simp only [q11EdgeS005G006082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P00LogH3 = N3.frac (6841190934367556794872388322738898451950778015309) (47760425878374808783309337006570298224738341449375) := by simp only [q11EdgeS005G006082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1364109897861302950593225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (47760425878374808783309337006570298224738341449375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (65150469666762190667428037675620036501388950495527323597199365762555484375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4683968734024492679881 : Int) * (6841190934367556794872388322738898451950778015309 : Int) * (65150469666762190667428037675620036501388950495527323597199365762555484375 : Int) = (32043924440069441190711782273384597383973211883612126214703855854298229 : Int) * 1364109897861302950593225 * 47760425878374808783309337006570298224738341449375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P00LogY ^ 2) * q11EdgeS005G006082P00LogH3) = N3.frac (32043924440069441190711782273384597383973211883612126214703855854298229) (65150469666762190667428037675620036501388950495527323597199365762555484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (65150469666762190667428037675620036501388950495527323597199365762555484375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (65150469666762190667428037675620036501388950495527323597199365762555484375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 65150469666762190667428037675620036501388950495527323597199365762555484375 + (32043924440069441190711782273384597383973211883612126214703855854298229 : Int) * 5) * (65150469666762190667428037675620036501388950495527323597199365762555484375 : Int) = (13062137857792507574676319317397391897661763310989076845654577008365395104 : Int) * 5 * 65150469666762190667428037675620036501388950495527323597199365762555484375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G006082P00LogY ^ 2) * q11EdgeS005G006082P00LogH3)) = N3.frac (13062137857792507574676319317397391897661763310989076845654577008365395104) (65150469666762190667428037675620036501388950495527323597199365762555484375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65150469666762190667428037675620036501388950495527323597199365762555484375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (65150469666762190667428037675620036501388950495527323597199365762555484375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13062137857792507574676319317397391897661763310989076845654577008365395104 : Int) * 65150469666762190667428037675620036501388950495527323597199365762555484375 = (13062137857792507574676319317397391897661763310989076845654577008365395104 : Int) * 65150469666762190667428037675620036501388950495527323597199365762555484375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G006082P00LogY ^ 2) * q11EdgeS005G006082P00LogH3)) = q11EdgeS005G006082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P00LogY ^ 2) 2 3 q11EdgeS005G006082P00LogH3 q11EdgeS005G006082P00LogH2 q11EdgeS005G006082P00LogH3_exact hBridge32
theorem q11EdgeS005G006082P00LogH1_exact : hsum (q11EdgeS005G006082P00LogY ^ 2) 1 5 = q11EdgeS005G006082P00LogH1 := by
  have hBridge1 : q11EdgeS005G006082P00LogY = N3.frac (68439526109) (1167951153885) := by simp only [q11EdgeS005G006082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1167951153885 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1167951153885 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1364109897861302950593225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68439526109 : Int) * (68439526109 : Int) * (1364109897861302950593225 : Int) = (4683968734024492679881 : Int) * 1167951153885 * 1167951153885 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogY) = N3.frac (4683968734024492679881) (1364109897861302950593225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P00LogY ^ 2) = (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogY) := pow_two q11EdgeS005G006082P00LogY
  have hBridge8 : (q11EdgeS005G006082P00LogY ^ 2) = N3.frac (4683968734024492679881) (1364109897861302950593225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P00LogH1 = N3.frac (29685316152906380434285788075170704995510891572898313109108226794048683846559591488070154846155749) (88872400522742887991356300866985405724453599785265554665599402096406510257932991360358383468359375) := by simp only [q11EdgeS005G006082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P00LogH2 = N3.frac (13062137857792507574676319317397391897661763310989076845654577008365395104) (65150469666762190667428037675620036501388950495527323597199365762555484375) := by simp only [q11EdgeS005G006082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1364109897861302950593225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (65150469666762190667428037675620036501388950495527323597199365762555484375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (88872400522742887991356300866985405724453599785265554665599402096406510257932991360358383468359375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4683968734024492679881 : Int) * (13062137857792507574676319317397391897661763310989076845654577008365395104 : Int) * (88872400522742887991356300866985405724453599785265554665599402096406510257932991360358383468359375 : Int) = (61182645325417770500354452842236420693024977809794887241759428579847093915261034617360356702624 : Int) * 1364109897861302950593225 * 65150469666762190667428037675620036501388950495527323597199365762555484375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P00LogY ^ 2) * q11EdgeS005G006082P00LogH2) = N3.frac (61182645325417770500354452842236420693024977809794887241759428579847093915261034617360356702624) (88872400522742887991356300866985405724453599785265554665599402096406510257932991360358383468359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (88872400522742887991356300866985405724453599785265554665599402096406510257932991360358383468359375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (88872400522742887991356300866985405724453599785265554665599402096406510257932991360358383468359375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 88872400522742887991356300866985405724453599785265554665599402096406510257932991360358383468359375 + (61182645325417770500354452842236420693024977809794887241759428579847093915261034617360356702624 : Int) * 3) * (88872400522742887991356300866985405724453599785265554665599402096406510257932991360358383468359375 : Int) = (29685316152906380434285788075170704995510891572898313109108226794048683846559591488070154846155749 : Int) * 3 * 88872400522742887991356300866985405724453599785265554665599402096406510257932991360358383468359375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G006082P00LogY ^ 2) * q11EdgeS005G006082P00LogH2)) = N3.frac (29685316152906380434285788075170704995510891572898313109108226794048683846559591488070154846155749) (88872400522742887991356300866985405724453599785265554665599402096406510257932991360358383468359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88872400522742887991356300866985405724453599785265554665599402096406510257932991360358383468359375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (88872400522742887991356300866985405724453599785265554665599402096406510257932991360358383468359375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (29685316152906380434285788075170704995510891572898313109108226794048683846559591488070154846155749 : Int) * 88872400522742887991356300866985405724453599785265554665599402096406510257932991360358383468359375 = (29685316152906380434285788075170704995510891572898313109108226794048683846559591488070154846155749 : Int) * 88872400522742887991356300866985405724453599785265554665599402096406510257932991360358383468359375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G006082P00LogY ^ 2) * q11EdgeS005G006082P00LogH2)) = q11EdgeS005G006082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P00LogY ^ 2) 1 4 q11EdgeS005G006082P00LogH2 q11EdgeS005G006082P00LogH1 q11EdgeS005G006082P00LogH2_exact hBridge32
theorem q11EdgeS005G006082P00LogH0_exact : hsum (q11EdgeS005G006082P00LogY ^ 2) 0 6 = q11EdgeS005G006082P00LogH0 := by
  have hBridge1 : q11EdgeS005G006082P00LogY = N3.frac (68439526109) (1167951153885) := by simp only [q11EdgeS005G006082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1167951153885 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1167951153885 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1364109897861302950593225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68439526109 : Int) * (68439526109 : Int) * (1364109897861302950593225 : Int) = (4683968734024492679881 : Int) * 1167951153885 * 1167951153885 := by decide +kernel
  have hBridge6 : (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogY) = N3.frac (4683968734024492679881) (1364109897861302950593225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P00LogY ^ 2) = (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogY) := pow_two q11EdgeS005G006082P00LogY
  have hBridge8 : (q11EdgeS005G006082P00LogY ^ 2) = N3.frac (4683968734024492679881) (1364109897861302950593225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G006082P00LogH0 = N3.frac (121370766292487453614041905171931767657257943113319811752769994500355707374485119431811379063969136871655607140237465020244) (121231721199767607891912901784543378669782039523594007836596245336471855988449733270484062764873697328512138380673740234375) := by simp only [q11EdgeS005G006082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G006082P00LogH1 = N3.frac (29685316152906380434285788075170704995510891572898313109108226794048683846559591488070154846155749) (88872400522742887991356300866985405724453599785265554665599402096406510257932991360358383468359375) := by simp only [q11EdgeS005G006082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1364109897861302950593225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (88872400522742887991356300866985405724453599785265554665599402096406510257932991360358383468359375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (121231721199767607891912901784543378669782039523594007836596245336471855988449733270484062764873697328512138380673740234375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4683968734024492679881 : Int) * (29685316152906380434285788075170704995510891572898313109108226794048683846559591488070154846155749 : Int) * (121231721199767607891912901784543378669782039523594007836596245336471855988449733270484062764873697328512138380673740234375 : Int) = (139045092719845722129003387388388987475903589725803916173749163883851386035386161327316299095439543143468759563724785869 : Int) * 1364109897861302950593225 * 88872400522742887991356300866985405724453599785265554665599402096406510257932991360358383468359375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G006082P00LogY ^ 2) * q11EdgeS005G006082P00LogH1) = N3.frac (139045092719845722129003387388388987475903589725803916173749163883851386035386161327316299095439543143468759563724785869) (121231721199767607891912901784543378669782039523594007836596245336471855988449733270484062764873697328512138380673740234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (121231721199767607891912901784543378669782039523594007836596245336471855988449733270484062764873697328512138380673740234375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (121231721199767607891912901784543378669782039523594007836596245336471855988449733270484062764873697328512138380673740234375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 121231721199767607891912901784543378669782039523594007836596245336471855988449733270484062764873697328512138380673740234375 + (139045092719845722129003387388388987475903589725803916173749163883851386035386161327316299095439543143468759563724785869 : Int) * 1) * (121231721199767607891912901784543378669782039523594007836596245336471855988449733270484062764873697328512138380673740234375 : Int) = (121370766292487453614041905171931767657257943113319811752769994500355707374485119431811379063969136871655607140237465020244 : Int) * 1 * 121231721199767607891912901784543378669782039523594007836596245336471855988449733270484062764873697328512138380673740234375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G006082P00LogY ^ 2) * q11EdgeS005G006082P00LogH1)) = N3.frac (121370766292487453614041905171931767657257943113319811752769994500355707374485119431811379063969136871655607140237465020244) (121231721199767607891912901784543378669782039523594007836596245336471855988449733270484062764873697328512138380673740234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (121231721199767607891912901784543378669782039523594007836596245336471855988449733270484062764873697328512138380673740234375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (121231721199767607891912901784543378669782039523594007836596245336471855988449733270484062764873697328512138380673740234375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (121370766292487453614041905171931767657257943113319811752769994500355707374485119431811379063969136871655607140237465020244 : Int) * 121231721199767607891912901784543378669782039523594007836596245336471855988449733270484062764873697328512138380673740234375 = (121370766292487453614041905171931767657257943113319811752769994500355707374485119431811379063969136871655607140237465020244 : Int) * 121231721199767607891912901784543378669782039523594007836596245336471855988449733270484062764873697328512138380673740234375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G006082P00LogY ^ 2) * q11EdgeS005G006082P00LogH1)) = q11EdgeS005G006082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G006082P00LogY ^ 2) 0 5 q11EdgeS005G006082P00LogH1 q11EdgeS005G006082P00LogH0 q11EdgeS005G006082P00LogH1_exact hBridge32
theorem q11EdgeS005G006082P00LogP0_exact : (q11EdgeS005G006082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G006082P00LogP0 := by
  have hBridge1 : q11EdgeS005G006082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G006082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G006082P00LogP1_exact : (q11EdgeS005G006082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G006082P00LogP1 := by
  have hBridge1 : q11EdgeS005G006082P00LogP1 = N3.frac (4683968734024492679881) (1364109897861302950593225) := by simp only [q11EdgeS005G006082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P00LogY = N3.frac (68439526109) (1167951153885) := by simp only [q11EdgeS005G006082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1167951153885 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1167951153885 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1364109897861302950593225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (68439526109 : Int) * (68439526109 : Int) * (1364109897861302950593225 : Int) = (4683968734024492679881 : Int) * 1167951153885 * 1167951153885 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogY) = N3.frac (4683968734024492679881) (1364109897861302950593225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P00LogY ^ 2) = (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogY) := pow_two q11EdgeS005G006082P00LogY
  have hBridge10 : (q11EdgeS005G006082P00LogY ^ 2) = N3.frac (4683968734024492679881) (1364109897861302950593225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1364109897861302950593225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1364109897861302950593225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (4683968734024492679881 : Int) * (1364109897861302950593225 : Int) = (4683968734024492679881 : Int) * 1 * 1364109897861302950593225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P00LogP0 * (q11EdgeS005G006082P00LogY ^ 2)) = N3.frac (4683968734024492679881) (1364109897861302950593225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1364109897861302950593225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1364109897861302950593225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4683968734024492679881 : Int) * 1364109897861302950593225 = (4683968734024492679881 : Int) * 1364109897861302950593225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P00LogP0 * (q11EdgeS005G006082P00LogY ^ 2)) = q11EdgeS005G006082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P00LogY ^ 2) 0 q11EdgeS005G006082P00LogP0 q11EdgeS005G006082P00LogP1 q11EdgeS005G006082P00LogP0_exact hBridge19
theorem q11EdgeS005G006082P00LogP2_exact : (q11EdgeS005G006082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G006082P00LogP2 := by
  have hBridge1 : q11EdgeS005G006082P00LogP2 = N3.frac (21939563101319008649549549572675753142174161) (1860795813443174368180883259996245385379415900625) := by simp only [q11EdgeS005G006082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P00LogP1 = N3.frac (4683968734024492679881) (1364109897861302950593225) := by simp only [q11EdgeS005G006082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P00LogY = N3.frac (68439526109) (1167951153885) := by simp only [q11EdgeS005G006082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1167951153885 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1167951153885 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1364109897861302950593225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (68439526109 : Int) * (68439526109 : Int) * (1364109897861302950593225 : Int) = (4683968734024492679881 : Int) * 1167951153885 * 1167951153885 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogY) = N3.frac (4683968734024492679881) (1364109897861302950593225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P00LogY ^ 2) = (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogY) := pow_two q11EdgeS005G006082P00LogY
  have hBridge10 : (q11EdgeS005G006082P00LogY ^ 2) = N3.frac (4683968734024492679881) (1364109897861302950593225) := hBridge9.trans hBridge8
  have hInt11 : (1364109897861302950593225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1364109897861302950593225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1860795813443174368180883259996245385379415900625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4683968734024492679881 : Int) * (4683968734024492679881 : Int) * (1860795813443174368180883259996245385379415900625 : Int) = (21939563101319008649549549572675753142174161 : Int) * 1364109897861302950593225 * 1364109897861302950593225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P00LogP1 * (q11EdgeS005G006082P00LogY ^ 2)) = N3.frac (21939563101319008649549549572675753142174161) (1860795813443174368180883259996245385379415900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1860795813443174368180883259996245385379415900625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1860795813443174368180883259996245385379415900625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21939563101319008649549549572675753142174161 : Int) * 1860795813443174368180883259996245385379415900625 = (21939563101319008649549549572675753142174161 : Int) * 1860795813443174368180883259996245385379415900625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P00LogP1 * (q11EdgeS005G006082P00LogY ^ 2)) = q11EdgeS005G006082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P00LogY ^ 2) 1 q11EdgeS005G006082P00LogP1 q11EdgeS005G006082P00LogP2 q11EdgeS005G006082P00LogP1_exact hBridge19
theorem q11EdgeS005G006082P00LogP3_exact : (q11EdgeS005G006082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G006082P00LogP3 := by
  have hBridge1 : q11EdgeS005G006082P00LogP3 = N3.frac (102764227604735669370135259429909975670377314473004025605722754841) (2538329987016708727302391078270910513041127941384181438851923341398265625) := by simp only [q11EdgeS005G006082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P00LogP2 = N3.frac (21939563101319008649549549572675753142174161) (1860795813443174368180883259996245385379415900625) := by simp only [q11EdgeS005G006082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P00LogY = N3.frac (68439526109) (1167951153885) := by simp only [q11EdgeS005G006082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1167951153885 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1167951153885 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1364109897861302950593225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (68439526109 : Int) * (68439526109 : Int) * (1364109897861302950593225 : Int) = (4683968734024492679881 : Int) * 1167951153885 * 1167951153885 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogY) = N3.frac (4683968734024492679881) (1364109897861302950593225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P00LogY ^ 2) = (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogY) := pow_two q11EdgeS005G006082P00LogY
  have hBridge10 : (q11EdgeS005G006082P00LogY ^ 2) = N3.frac (4683968734024492679881) (1364109897861302950593225) := hBridge9.trans hBridge8
  have hInt11 : (1860795813443174368180883259996245385379415900625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1364109897861302950593225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2538329987016708727302391078270910513041127941384181438851923341398265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21939563101319008649549549572675753142174161 : Int) * (4683968734024492679881 : Int) * (2538329987016708727302391078270910513041127941384181438851923341398265625 : Int) = (102764227604735669370135259429909975670377314473004025605722754841 : Int) * 1860795813443174368180883259996245385379415900625 * 1364109897861302950593225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P00LogP2 * (q11EdgeS005G006082P00LogY ^ 2)) = N3.frac (102764227604735669370135259429909975670377314473004025605722754841) (2538329987016708727302391078270910513041127941384181438851923341398265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2538329987016708727302391078270910513041127941384181438851923341398265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2538329987016708727302391078270910513041127941384181438851923341398265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (102764227604735669370135259429909975670377314473004025605722754841 : Int) * 2538329987016708727302391078270910513041127941384181438851923341398265625 = (102764227604735669370135259429909975670377314473004025605722754841 : Int) * 2538329987016708727302391078270910513041127941384181438851923341398265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P00LogP2 * (q11EdgeS005G006082P00LogY ^ 2)) = q11EdgeS005G006082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P00LogY ^ 2) 2 q11EdgeS005G006082P00LogP2 q11EdgeS005G006082P00LogP3 q11EdgeS005G006082P00LogP2_exact hBridge19
theorem q11EdgeS005G006082P00LogP4_exact : (q11EdgeS005G006082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G006082P00LogP4 := by
  have hBridge1 : q11EdgeS005G006082P00LogP4 = N3.frac (481344429076758556994216042670181970285635702565179592931212550963176435849958056053921) (3462561059327644986676219514298132690563127264360995636322054627132721178880506156897079875390625) := by simp only [q11EdgeS005G006082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P00LogP3 = N3.frac (102764227604735669370135259429909975670377314473004025605722754841) (2538329987016708727302391078270910513041127941384181438851923341398265625) := by simp only [q11EdgeS005G006082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P00LogY = N3.frac (68439526109) (1167951153885) := by simp only [q11EdgeS005G006082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1167951153885 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1167951153885 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1364109897861302950593225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (68439526109 : Int) * (68439526109 : Int) * (1364109897861302950593225 : Int) = (4683968734024492679881 : Int) * 1167951153885 * 1167951153885 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogY) = N3.frac (4683968734024492679881) (1364109897861302950593225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P00LogY ^ 2) = (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogY) := pow_two q11EdgeS005G006082P00LogY
  have hBridge10 : (q11EdgeS005G006082P00LogY ^ 2) = N3.frac (4683968734024492679881) (1364109897861302950593225) := hBridge9.trans hBridge8
  have hInt11 : (2538329987016708727302391078270910513041127941384181438851923341398265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1364109897861302950593225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3462561059327644986676219514298132690563127264360995636322054627132721178880506156897079875390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (102764227604735669370135259429909975670377314473004025605722754841 : Int) * (4683968734024492679881 : Int) * (3462561059327644986676219514298132690563127264360995636322054627132721178880506156897079875390625 : Int) = (481344429076758556994216042670181970285635702565179592931212550963176435849958056053921 : Int) * 2538329987016708727302391078270910513041127941384181438851923341398265625 * 1364109897861302950593225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P00LogP3 * (q11EdgeS005G006082P00LogY ^ 2)) = N3.frac (481344429076758556994216042670181970285635702565179592931212550963176435849958056053921) (3462561059327644986676219514298132690563127264360995636322054627132721178880506156897079875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3462561059327644986676219514298132690563127264360995636322054627132721178880506156897079875390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3462561059327644986676219514298132690563127264360995636322054627132721178880506156897079875390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (481344429076758556994216042670181970285635702565179592931212550963176435849958056053921 : Int) * 3462561059327644986676219514298132690563127264360995636322054627132721178880506156897079875390625 = (481344429076758556994216042670181970285635702565179592931212550963176435849958056053921 : Int) * 3462561059327644986676219514298132690563127264360995636322054627132721178880506156897079875390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P00LogP3 * (q11EdgeS005G006082P00LogY ^ 2)) = q11EdgeS005G006082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P00LogY ^ 2) 3 q11EdgeS005G006082P00LogP3 q11EdgeS005G006082P00LogP4 q11EdgeS005G006082P00LogP3_exact hBridge19
theorem q11EdgeS005G006082P00LogP5_exact : (q11EdgeS005G006082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G006082P00LogP5 := by
  have hBridge1 : q11EdgeS005G006082P00LogP5 = N3.frac (2254602256092406982041744718421929050010110083591648739780160475726838090310670728430180936920219741127863401) (4723313812977958749035567601995196571549949591828337967659593974148254129420119478070807640189884311500472923922353515625) := by simp only [q11EdgeS005G006082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P00LogP4 = N3.frac (481344429076758556994216042670181970285635702565179592931212550963176435849958056053921) (3462561059327644986676219514298132690563127264360995636322054627132721178880506156897079875390625) := by simp only [q11EdgeS005G006082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P00LogY = N3.frac (68439526109) (1167951153885) := by simp only [q11EdgeS005G006082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1167951153885 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1167951153885 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1364109897861302950593225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (68439526109 : Int) * (68439526109 : Int) * (1364109897861302950593225 : Int) = (4683968734024492679881 : Int) * 1167951153885 * 1167951153885 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogY) = N3.frac (4683968734024492679881) (1364109897861302950593225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P00LogY ^ 2) = (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogY) := pow_two q11EdgeS005G006082P00LogY
  have hBridge10 : (q11EdgeS005G006082P00LogY ^ 2) = N3.frac (4683968734024492679881) (1364109897861302950593225) := hBridge9.trans hBridge8
  have hInt11 : (3462561059327644986676219514298132690563127264360995636322054627132721178880506156897079875390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1364109897861302950593225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4723313812977958749035567601995196571549949591828337967659593974148254129420119478070807640189884311500472923922353515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (481344429076758556994216042670181970285635702565179592931212550963176435849958056053921 : Int) * (4683968734024492679881 : Int) * (4723313812977958749035567601995196571549949591828337967659593974148254129420119478070807640189884311500472923922353515625 : Int) = (2254602256092406982041744718421929050010110083591648739780160475726838090310670728430180936920219741127863401 : Int) * 3462561059327644986676219514298132690563127264360995636322054627132721178880506156897079875390625 * 1364109897861302950593225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P00LogP4 * (q11EdgeS005G006082P00LogY ^ 2)) = N3.frac (2254602256092406982041744718421929050010110083591648739780160475726838090310670728430180936920219741127863401) (4723313812977958749035567601995196571549949591828337967659593974148254129420119478070807640189884311500472923922353515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4723313812977958749035567601995196571549949591828337967659593974148254129420119478070807640189884311500472923922353515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4723313812977958749035567601995196571549949591828337967659593974148254129420119478070807640189884311500472923922353515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2254602256092406982041744718421929050010110083591648739780160475726838090310670728430180936920219741127863401 : Int) * 4723313812977958749035567601995196571549949591828337967659593974148254129420119478070807640189884311500472923922353515625 = (2254602256092406982041744718421929050010110083591648739780160475726838090310670728430180936920219741127863401 : Int) * 4723313812977958749035567601995196571549949591828337967659593974148254129420119478070807640189884311500472923922353515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P00LogP4 * (q11EdgeS005G006082P00LogY ^ 2)) = q11EdgeS005G006082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P00LogY ^ 2) 4 q11EdgeS005G006082P00LogP4 q11EdgeS005G006082P00LogP5 q11EdgeS005G006082P00LogP4_exact hBridge19
theorem q11EdgeS005G006082P00LogP6_exact : (q11EdgeS005G006082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G006082P00LogP6 := by
  have hBridge1 : q11EdgeS005G006082P00LogP6 = N3.frac (10560486475197916570004283450063867259380708807153801186731754105115508080542236154682269036486973027199381662662525782170188935281) (6443119122988244696112808963120698199131268151663604288696080298891774279814081505292191920506333455359466815708730866656123344869521758056640625) := by simp only [q11EdgeS005G006082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082P00LogP5 = N3.frac (2254602256092406982041744718421929050010110083591648739780160475726838090310670728430180936920219741127863401) (4723313812977958749035567601995196571549949591828337967659593974148254129420119478070807640189884311500472923922353515625) := by simp only [q11EdgeS005G006082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P00LogY = N3.frac (68439526109) (1167951153885) := by simp only [q11EdgeS005G006082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1167951153885 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1167951153885 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1364109897861302950593225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (68439526109 : Int) * (68439526109 : Int) * (1364109897861302950593225 : Int) = (4683968734024492679881 : Int) * 1167951153885 * 1167951153885 := by decide +kernel
  have hBridge8 : (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogY) = N3.frac (4683968734024492679881) (1364109897861302950593225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P00LogY ^ 2) = (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogY) := pow_two q11EdgeS005G006082P00LogY
  have hBridge10 : (q11EdgeS005G006082P00LogY ^ 2) = N3.frac (4683968734024492679881) (1364109897861302950593225) := hBridge9.trans hBridge8
  have hInt11 : (4723313812977958749035567601995196571549949591828337967659593974148254129420119478070807640189884311500472923922353515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1364109897861302950593225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6443119122988244696112808963120698199131268151663604288696080298891774279814081505292191920506333455359466815708730866656123344869521758056640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2254602256092406982041744718421929050010110083591648739780160475726838090310670728430180936920219741127863401 : Int) * (4683968734024492679881 : Int) * (6443119122988244696112808963120698199131268151663604288696080298891774279814081505292191920506333455359466815708730866656123344869521758056640625 : Int) = (10560486475197916570004283450063867259380708807153801186731754105115508080542236154682269036486973027199381662662525782170188935281 : Int) * 4723313812977958749035567601995196571549949591828337967659593974148254129420119478070807640189884311500472923922353515625 * 1364109897861302950593225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G006082P00LogP5 * (q11EdgeS005G006082P00LogY ^ 2)) = N3.frac (10560486475197916570004283450063867259380708807153801186731754105115508080542236154682269036486973027199381662662525782170188935281) (6443119122988244696112808963120698199131268151663604288696080298891774279814081505292191920506333455359466815708730866656123344869521758056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6443119122988244696112808963120698199131268151663604288696080298891774279814081505292191920506333455359466815708730866656123344869521758056640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6443119122988244696112808963120698199131268151663604288696080298891774279814081505292191920506333455359466815708730866656123344869521758056640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10560486475197916570004283450063867259380708807153801186731754105115508080542236154682269036486973027199381662662525782170188935281 : Int) * 6443119122988244696112808963120698199131268151663604288696080298891774279814081505292191920506333455359466815708730866656123344869521758056640625 = (10560486475197916570004283450063867259380708807153801186731754105115508080542236154682269036486973027199381662662525782170188935281 : Int) * 6443119122988244696112808963120698199131268151663604288696080298891774279814081505292191920506333455359466815708730866656123344869521758056640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G006082P00LogP5 * (q11EdgeS005G006082P00LogY ^ 2)) = q11EdgeS005G006082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P00LogY ^ 2) 5 q11EdgeS005G006082P00LogP5 q11EdgeS005G006082P00LogP6 q11EdgeS005G006082P00LogP5_exact hBridge19
def q11EdgeS005G006082P00LogPositive : QI := ⟨((111391174921 : Rat) / 137438953472), ((445564699685 : Rat) / 549755813888)⟩
theorem q11EdgeS005G006082P00LogPositive_exact : logPos q11EdgeS005G006082P00LogArgument q11EdgeS005G006082P00LogK = q11EdgeS005G006082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G006082P00LogArgument q11EdgeS005G006082P00LogK q11EdgeS005G006082P00LogDown q11EdgeS005G006082P00LogUp q11EdgeS005G006082P00LogY q11EdgeS005G006082P00LogH0 q11EdgeS005G006082P00LogP6 q11EdgeS005G006082P00LogPositive
    q11EdgeS005G006082P00LogDown_exact q11EdgeS005G006082P00LogUp_exact q11EdgeS005G006082P00LogY_exact q11EdgeS005G006082P00LogH0_exact q11EdgeS005G006082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P00LogDown = N3.frac (618195339997) (549755813888) := by simp only [q11EdgeS005G006082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082P00LogUp = N3.frac (1236390679995) (1099511627776) := by simp only [q11EdgeS005G006082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G006082P00LogY = N3.frac (68439526109) (1167951153885) := by simp only [q11EdgeS005G006082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G006082P00LogH0 = N3.frac (121370766292487453614041905171931767657257943113319811752769994500355707374485119431811379063969136871655607140237465020244) (121231721199767607891912901784543378669782039523594007836596245336471855988449733270484062764873697328512138380673740234375) := by simp only [q11EdgeS005G006082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G006082P00LogP6 = N3.frac (10560486475197916570004283450063867259380708807153801186731754105115508080542236154682269036486973027199381662662525782170188935281) (6443119122988244696112808963120698199131268151663604288696080298891774279814081505292191920506333455359466815708730866656123344869521758056640625) := by simp only [q11EdgeS005G006082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (618195339997 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G006082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1167951153885 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1167951153885 ≤ (68439526109 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G006082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1167951153885 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (121231721199767607891912901784543378669782039523594007836596245336471855988449733270484062764873697328512138380673740234375 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (141592728662733194231205905999176114775208429443030297135024317271590854276537413205582335918736998241121993931936690290457031591796875 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (68439526109 : Int) * (121370766292487453614041905171931767657257943113319811752769994500355707374485119431811379063969136871655607140237465020244 : Int) * (141592728662733194231205905999176114775208429443030297135024317271590854276537413205582335918736998241121993931936690290457031591796875 : Int) = (8306557728544032212173147378034526346545426761051688002120667091678880844643238171785438122611811724097868506930528811712963451550596 : Int) * 1167951153885 * 121231721199767607891912901784543378669782039523594007836596245336471855988449733270484062764873697328512138380673740234375 := by decide +kernel
  have hBridge21 : (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogH0) = N3.frac (8306557728544032212173147378034526346545426761051688002120667091678880844643238171785438122611811724097868506930528811712963451550596) (141592728662733194231205905999176114775208429443030297135024317271590854276537413205582335918736998241121993931936690290457031591796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (141592728662733194231205905999176114775208429443030297135024317271590854276537413205582335918736998241121993931936690290457031591796875 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (141592728662733194231205905999176114775208429443030297135024317271590854276537413205582335918736998241121993931936690290457031591796875 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (8306557728544032212173147378034526346545426761051688002120667091678880844643238171785438122611811724097868506930528811712963451550596 : Int) * (141592728662733194231205905999176114775208429443030297135024317271590854276537413205582335918736998241121993931936690290457031591796875 : Int) = (16613115457088064424346294756069052693090853522103376004241334183357761689286476343570876245223623448195737013861057623425926903101192 : Int) * 1 * 141592728662733194231205905999176114775208429443030297135024317271590854276537413205582335918736998241121993931936690290457031591796875 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogH0)) = N3.frac (16613115457088064424346294756069052693090853522103376004241334183357761689286476343570876245223623448195737013861057623425926903101192) (141592728662733194231205905999176114775208429443030297135024317271590854276537413205582335918736998241121993931936690290457031591796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1167951153885 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (6443119122988244696112808963120698199131268151663604288696080298891774279814081505292191920506333455359466815708730866656123344869521758056640625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (7525248414312629622115686402605389872202206142318857811340621647167263456843821357377453287636246352637668404865378859779935332141243732090367213155517578125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (68439526109 : Int) * (10560486475197916570004283450063867259380708807153801186731754105115508080542236154682269036486973027199381662662525782170188935281 : Int) * (7525248414312629622115686402605389872202206142318857811340621647167263456843821357377453287636246352637668404865378859779935332141243732090367213155517578125 : Int) = (722754689843049192035211883422482641015896295578128822297923069456420745739070846185620914322012464133390848450447763724722292317626910751629 : Int) * 1167951153885 * 6443119122988244696112808963120698199131268151663604288696080298891774279814081505292191920506333455359466815708730866656123344869521758056640625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogP6) = N3.frac (722754689843049192035211883422482641015896295578128822297923069456420745739070846185620914322012464133390848450447763724722292317626910751629) (7525248414312629622115686402605389872202206142318857811340621647167263456843821357377453287636246352637668404865378859779935332141243732090367213155517578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1167951153885 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1167951153885 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1364109897861302950593225 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (68439526109 : Int) * (68439526109 : Int) * (1364109897861302950593225 : Int) = (4683968734024492679881 : Int) * 1167951153885 * 1167951153885 := by decide +kernel
  have hBridge36 : (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogY) = N3.frac (4683968734024492679881) (1364109897861302950593225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G006082P00LogY ^ 2) = (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogY) := pow_two q11EdgeS005G006082P00LogY
  have hBridge38 : (q11EdgeS005G006082P00LogY ^ 2) = N3.frac (4683968734024492679881) (1364109897861302950593225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1364109897861302950593225 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1364109897861302950593225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1364109897861302950593225 - (4683968734024492679881 : Int) * 1) * (1364109897861302950593225 : Int) = (1359425929127278457913344 : Int) * 1 * 1364109897861302950593225 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G006082P00LogY ^ 2)) = N3.frac (1359425929127278457913344) (1364109897861302950593225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (7525248414312629622115686402605389872202206142318857811340621647167263456843821357377453287636246352637668404865378859779935332141243732090367213155517578125 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1364109897861302950593225 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (7499408833246858613097263107222645658948066942843273547431559909714374877237026483843729043749876998817164213463378346438289145216409850855450214400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1359425929127278457913344 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (722754689843049192035211883422482641015896295578128822297923069456420745739070846185620914322012464133390848450447763724722292317626910751629 : Int) * 1364109897861302950593225 * (7499408833246858613097263107222645658948066942843273547431559909714374877237026483843729043749876998817164213463378346438289145216409850855450214400000000000 : Int) = (722754689843049192035211883422482641015896295578128822297923069456420745739070846185620914322012464133390848450447763724722292317626910751629 : Int) * 7525248414312629622115686402605389872202206142318857811340621647167263456843821357377453287636246352637668404865378859779935332141243732090367213155517578125 * (1359425929127278457913344 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogP6) / ((1 : Rat) - (q11EdgeS005G006082P00LogY ^ 2))) = N3.frac (722754689843049192035211883422482641015896295578128822297923069456420745739070846185620914322012464133390848450447763724722292317626910751629) (7499408833246858613097263107222645658948066942843273547431559909714374877237026483843729043749876998817164213463378346438289145216409850855450214400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (7499408833246858613097263107222645658948066942843273547431559909714374877237026483843729043749876998817164213463378346438289145216409850855450214400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3749704416623429306548631553611322829474033471421636773715779954857187438618513241921864521874938499408582106731689173219144572608204925427725107200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (722754689843049192035211883422482641015896295578128822297923069456420745739070846185620914322012464133390848450447763724722292317626910751629 : Int) * (3749704416623429306548631553611322829474033471421636773715779954857187438618513241921864521874938499408582106731689173219144572608204925427725107200000000000 : Int) = (722754689843049192035211883422482641015896295578128822297923069456420745739070846185620914322012464133390848450447763724722292317626910751629 : Int) * 1 * 7499408833246858613097263107222645658948066942843273547431559909714374877237026483843729043749876998817164213463378346438289145216409850855450214400000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogP6) / ((1 : Rat) - (q11EdgeS005G006082P00LogY ^ 2)))) = N3.frac (722754689843049192035211883422482641015896295578128822297923069456420745739070846185620914322012464133390848450447763724722292317626910751629) (3749704416623429306548631553611322829474033471421636773715779954857187438618513241921864521874938499408582106731689173219144572608204925427725107200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G006082P00LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G006082P00LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G006082P00LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G006082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1236390679995 : Int) * 549755813888 - (618195339997 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G006082P00LogUp - q11EdgeS005G006082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1236390679994 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (618195339997 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1236390679994 : Int) = (1 : Int) * 1099511627776 * (618195339997 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G006082P00LogUp - q11EdgeS005G006082P00LogDown) / q11EdgeS005G006082P00LogDown) = N3.frac (1) (1236390679994) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (141592728662733194231205905999176114775208429443030297135024317271590854276537413205582335918736998241121993931936690290457031591796875 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (3749704416623429306548631553611322829474033471421636773715779954857187438618513241921864521874938499408582106731689173219144572608204925427725107200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (288727240080004056604244629628071857869500577299466031576115056524003432773625519627983568184370264454460822218340066337874132090831779257934833254400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((16613115457088064424346294756069052693090853522103376004241334183357761689286476343570876245223623448195737013861057623425926903101192 : Int) * 3749704416623429306548631553611322829474033471421636773715779954857187438618513241921864521874938499408582106731689173219144572608204925427725107200000000000 - (722754689843049192035211883422482641015896295578128822297923069456420745739070846185620914322012464133390848450447763724722292317626910751629 : Int) * 141592728662733194231205905999176114775208429443030297135024317271590854276537413205582335918736998241121993931936690290457031591796875) * (288727240080004056604244629628071857869500577299466031576115056524003432773625519627983568184370264454460822218340066337874132090831779257934833254400000000000 : Int) = (33876449873925984344978861850556759922582158589742244603925424395100527831197360204071831965530133557662729159531239897533518960752318835842300563738070783639 : Int) * 141592728662733194231205905999176114775208429443030297135024317271590854276537413205582335918736998241121993931936690290457031591796875 * 3749704416623429306548631553611322829474033471421636773715779954857187438618513241921864521874938499408582106731689173219144572608204925427725107200000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogP6) / ((1 : Rat) - (q11EdgeS005G006082P00LogY ^ 2))))) = N3.frac (33876449873925984344978861850556759922582158589742244603925424395100527831197360204071831965530133557662729159531239897533518960752318835842300563738070783639) (288727240080004056604244629628071857869500577299466031576115056524003432773625519627983568184370264454460822218340066337874132090831779257934833254400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G006082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (288727240080004056604244629628071857869500577299466031576115056524003432773625519627983568184370264454460822218340066337874132090831779257934833254400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2819601953906289615275826461211639237006841575190097964610498598867221023179936715117027033050490863813093966975977210330802071199529094315769856000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((33876449873925984344978861850556759922582158589742244603925424395100527831197360204071831965530133557662729159531239897533518960752318835842300563738070783639 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 288727240080004056604244629628071857869500577299466031576115056524003432773625519627983568184370264454460822218340066337874132090831779257934833254400000000000) * (2819601953906289615275826461211639237006841575190097964610498598867221023179936715117027033050490863813093966975977210330802071199529094315769856000000000000000000000 : Int) = (2285223850451515960473493341965607016551157752315299678319435200195536592584775528928136635193777033778470811854513505503872632735831127367807154719498205416956143327 : Int) * 288727240080004056604244629628071857869500577299466031576115056524003432773625519627983568184370264454460822218340066337874132090831779257934833254400000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogP6) / ((1 : Rat) - (q11EdgeS005G006082P00LogY ^ 2))))) + ((q11EdgeS005G006082P00LogK : Rat) * L2.lo)) = N3.frac (2285223850451515960473493341965607016551157752315299678319435200195536592584775528928136635193777033778470811854513505503872632735831127367807154719498205416956143327) (2819601953906289615275826461211639237006841575190097964610498598867221023179936715117027033050490863813093966975977210330802071199529094315769856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (141592728662733194231205905999176114775208429443030297135024317271590854276537413205582335918736998241121993931936690290457031591796875 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (3749704416623429306548631553611322829474033471421636773715779954857187438618513241921864521874938499408582106731689173219144572608204925427725107200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (57745448016000811320848925925614371573900115459893206315223011304800686554725103925596713636874052890892164443668013267574826418166355851586966650880000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((16613115457088064424346294756069052693090853522103376004241334183357761689286476343570876245223623448195737013861057623425926903101192 : Int) * 3749704416623429306548631553611322829474033471421636773715779954857187438618513241921864521874938499408582106731689173219144572608204925427725107200000000000 + (722754689843049192035211883422482641015896295578128822297923069456420745739070846185620914322012464133390848450447763724722292317626910751629 : Int) * 141592728662733194231205905999176114775208429443030297135024317271590854276537413205582335918736998241121993931936690290457031591796875) * (57745448016000811320848925925614371573900115459893206315223011304800686554725103925596713636874052890892164443668013267574826418166355851586966650880000000000 : Int) = (6775289974785219129840219536026466669042441130413792210390988685387832342270011298573335156488089228656706949890143287944836065941586488615063495656465306901 : Int) * 141592728662733194231205905999176114775208429443030297135024317271590854276537413205582335918736998241121993931936690290457031591796875 * 3749704416623429306548631553611322829474033471421636773715779954857187438618513241921864521874938499408582106731689173219144572608204925427725107200000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogP6) / ((1 : Rat) - (q11EdgeS005G006082P00LogY ^ 2))))) = N3.frac (6775289974785219129840219536026466669042441130413792210390988685387832342270011298573335156488089228656706949890143287944836065941586488615063495656465306901) (57745448016000811320848925925614371573900115459893206315223011304800686554725103925596713636874052890892164443668013267574826418166355851586966650880000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (57745448016000811320848925925614371573900115459893206315223011304800686554725103925596713636874052890892164443668013267574826418166355851586966650880000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1236390679994 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (57745448016000811320848925925614371573900115459893206315223011304800686554725103925596713636874052890892164443668013267574826418166355851586966650880000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((6775289974785219129840219536026466669042441130413792210390988685387832342270011298573335156488089228656706949890143287944836065941586488615063495656465306901 : Int) * 1236390679994 + (1 : Int) * 57745448016000811320848925925614371573900115459893206315223011304800686554725103925596713636874052890892164443668013267574826418166355851586966650880000000000) * (57745448016000811320848925925614371573900115459893206315223011304800686554725103925596713636874052890892164443668013267574826418166355851586966650880000000000 : Int) = (6775289974831923985312181715855969022622614822515208857766963491506137003173400277953336175099679474345507834708382915691445617409618004128407987176465306901 : Int) * 57745448016000811320848925925614371573900115459893206315223011304800686554725103925596713636874052890892164443668013267574826418166355851586966650880000000000 * 1236390679994 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogP6) / ((1 : Rat) - (q11EdgeS005G006082P00LogY ^ 2))))) + ((q11EdgeS005G006082P00LogUp - q11EdgeS005G006082P00LogDown) / q11EdgeS005G006082P00LogDown)) = N3.frac (6775289974831923985312181715855969022622614822515208857766963491506137003173400277953336175099679474345507834708382915691445617409618004128407987176465306901) (57745448016000811320848925925614371573900115459893206315223011304800686554725103925596713636874052890892164443668013267574826418166355851586966650880000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G006082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (57745448016000811320848925925614371573900115459893206315223011304800686554725103925596713636874052890892164443668013267574826418166355851586966650880000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (2819601953906289615275826461211639237006841575190097964610498598867221023179936715117027033050490863813093966975977210330802071199529094315769856000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((6775289974831923985312181715855969022622614822515208857766963491506137003173400277953336175099679474345507834708382915691445617409618004128407987176465306901 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 57745448016000811320848925925614371573900115459893206315223011304800686554725103925596713636874052890892164443668013267574826418166355851586966650880000000000) * (2819601953906289615275826461211639237006841575190097964610498598867221023179936715117027033050490863813093966975977210330802071199529094315769856000000000000000000000 : Int) = (2285223850453797557952700119004699684980212050679185142604385333396021194305925492231055115103365796802814499180636991298581323639289245054697911596793982078322694433 : Int) * 57745448016000811320848925925614371573900115459893206315223011304800686554725103925596713636874052890892164443668013267574826418166355851586966650880000000000 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogP6) / ((1 : Rat) - (q11EdgeS005G006082P00LogY ^ 2))))) + ((q11EdgeS005G006082P00LogUp - q11EdgeS005G006082P00LogDown) / q11EdgeS005G006082P00LogDown)) + ((q11EdgeS005G006082P00LogK : Rat) * L2.hi)) = N3.frac (2285223850453797557952700119004699684980212050679185142604385333396021194305925492231055115103365796802814499180636991298581323639289245054697911596793982078322694433) (2819601953906289615275826461211639237006841575190097964610498598867221023179936715117027033050490863813093966975977210330802071199529094315769856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2819601953906289615275826461211639237006841575190097964610498598867221023179936715117027033050490863813093966975977210330802071199529094315769856000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (891129399368 : Int) * 2819601953906289615275826461211639237006841575190097964610498598867221023179936715117027033050490863813093966975977210330802071199529094315769856000000000000000000000 ≤ (2285223850451515960473493341965607016551157752315299678319435200195536592584775528928136635193777033778470811854513505503872632735831127367807154719498205416956143327 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (2285223850451515960473493341965607016551157752315299678319435200195536592584775528928136635193777033778470811854513505503872632735831127367807154719498205416956143327 : Int) * 1099511627776 < ((891129399368 : Int)+1) * 2819601953906289615275826461211639237006841575190097964610498598867221023179936715117027033050490863813093966975977210330802071199529094315769856000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogP6) / ((1 : Rat) - (q11EdgeS005G006082P00LogY ^ 2))))) + ((q11EdgeS005G006082P00LogK : Rat) * L2.lo))) = N3.frac (891129399368) 1099511627776 := root129_rdn_cert (891129399368 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2819601953906289615275826461211639237006841575190097964610498598867221023179936715117027033050490863813093966975977210330802071199529094315769856000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((891129399370 : Int)-1) * 2819601953906289615275826461211639237006841575190097964610498598867221023179936715117027033050490863813093966975977210330802071199529094315769856000000000000000000000 < (2285223850453797557952700119004699684980212050679185142604385333396021194305925492231055115103365796802814499180636991298581323639289245054697911596793982078322694433 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (2285223850453797557952700119004699684980212050679185142604385333396021194305925492231055115103365796802814499180636991298581323639289245054697911596793982078322694433 : Int) * 1099511627776 ≤ (891129399370 : Int) * 2819601953906289615275826461211639237006841575190097964610498598867221023179936715117027033050490863813093966975977210330802071199529094315769856000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogP6) / ((1 : Rat) - (q11EdgeS005G006082P00LogY ^ 2))))) + ((q11EdgeS005G006082P00LogUp - q11EdgeS005G006082P00LogDown) / q11EdgeS005G006082P00LogDown)) + ((q11EdgeS005G006082P00LogK : Rat) * L2.hi))) = N3.frac (891129399370) 1099511627776 := root129_rup_cert (891129399370 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G006082P00LogPositive.lo = N3.frac (111391174921) (137438953472) := by simp only [q11EdgeS005G006082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G006082P00LogPositive.hi = N3.frac (445564699685) (549755813888) := by simp only [q11EdgeS005G006082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (891129399368 : Int) * 137438953472 = (111391174921 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogP6) / ((1 : Rat) - (q11EdgeS005G006082P00LogY ^ 2))))) + ((q11EdgeS005G006082P00LogK : Rat) * L2.lo))) = q11EdgeS005G006082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (891129399370 : Int) * 549755813888 = (445564699685 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G006082P00LogY * q11EdgeS005G006082P00LogP6) / ((1 : Rat) - (q11EdgeS005G006082P00LogY ^ 2))))) + ((q11EdgeS005G006082P00LogUp - q11EdgeS005G006082P00LogDown) / q11EdgeS005G006082P00LogDown)) + ((q11EdgeS005G006082P00LogK : Rat) * L2.hi))) = q11EdgeS005G006082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G006082P00LogValue : QI := ⟨((111391174921 : Rat) / 137438953472), ((445564699685 : Rat) / 549755813888)⟩
theorem q11EdgeS005G006082P00LogValue_exact : logI q11EdgeS005G006082P00LogArgument = q11EdgeS005G006082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G006082P00LogArgument q11EdgeS005G006082P00LogK q11EdgeS005G006082P00LogPositive q11EdgeS005G006082P00LogValue q11EdgeS005G006082P00LogK_exact q11EdgeS005G006082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P00LogArgument = N3.frac (195132476262227904257551699307898390519565441) (86764818790134910858443924638745036025000000) := by simp only [q11EdgeS005G006082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (86764818790134910858443924638745036025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 86764818790134910858443924638745036025000000 < (195132476262227904257551699307898390519565441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G006082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082P00LogPositive.lo = N3.frac (111391174921) (137438953472) := by simp only [q11EdgeS005G006082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G006082P00LogPositive.hi = N3.frac (445564699685) (549755813888) := by simp only [q11EdgeS005G006082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G006082P00LogValue.lo = N3.frac (111391174921) (137438953472) := by simp only [q11EdgeS005G006082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G006082P00LogValue.hi = N3.frac (445564699685) (549755813888) := by simp only [q11EdgeS005G006082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (111391174921 : Int) * 137438953472 = (111391174921 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G006082P00LogPositive.lo = q11EdgeS005G006082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (445564699685 : Int) * 549755813888 = (445564699685 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G006082P00LogPositive.hi = q11EdgeS005G006082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G006082P00AtanMagnitude : Rat := ((9055231653117275726271 : Rat) / 10636505815850000000000)
def q11EdgeS005G006082P00AtanReduced : Rat := ((9055231653117275726271 : Rat) / 10636505815850000000000)
def q11EdgeS005G006082P00AtanRatio : Rat := ((4311409164919102905084 : Rat) / 69711718222751827178813)
def q11EdgeS005G006082P00AtanDown : Rat := ((68000683813 : Rat) / 1099511627776)
def q11EdgeS005G006082P00AtanUp : Rat := ((34000341907 : Rat) / 549755813888)
def q11EdgeS005G006082P00AtanIndex : Nat := 3
theorem q11EdgeS005G006082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G006082P00AtanArgument = q11EdgeS005G006082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G006082P00AtanArgument = N3.frac (9055231653117275726271) (10636505815850000000000) := by simp only [q11EdgeS005G006082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 10636505815850000000000 ≤ (9055231653117275726271 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G006082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G006082P00AtanMagnitude = N3.frac (9055231653117275726271) (10636505815850000000000) := by simp only [q11EdgeS005G006082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9055231653117275726271 : Int) * 10636505815850000000000 = (9055231653117275726271 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G006082P00AtanArgument = q11EdgeS005G006082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G006082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G006082P00AtanMagnitude = q11EdgeS005G006082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G006082P00AtanMagnitude = N3.frac (9055231653117275726271) (10636505815850000000000) := by simp only [q11EdgeS005G006082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (9055231653117275726271 : Int) * 1 ≤ (1 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G006082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G006082P00AtanReduced = N3.frac (9055231653117275726271) (10636505815850000000000) := by simp only [q11EdgeS005G006082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9055231653117275726271 : Int) * 10636505815850000000000 = (9055231653117275726271 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G006082P00AtanMagnitude = q11EdgeS005G006082P00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G006082P00AtanIndex_exact : atIdx q11EdgeS005G006082P00AtanReduced = q11EdgeS005G006082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G006082P00AtanReduced = N3.frac (9055231653117275726271) (10636505815850000000000) := by simp only [q11EdgeS005G006082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 10636505815850000000000 ≤ (9055231653117275726271 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G006082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 10636505815850000000000 ≤ (9055231653117275726271 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G006082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 10636505815850000000000 ≤ (9055231653117275726271 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G006082P00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G006082P00AtanIndex]
theorem q11EdgeS005G006082P00AtanRatio_exact : (q11EdgeS005G006082P00AtanReduced - (q11EdgeS005G006082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G006082P00AtanReduced * ((q11EdgeS005G006082P00AtanIndex : Rat) / 4)) = q11EdgeS005G006082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G006082P00AtanReduced = N3.frac (9055231653117275726271) (10636505815850000000000) := by simp only [q11EdgeS005G006082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G006082P00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G006082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G006082P00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G006082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((9055231653117275726271 : Int) * 4 - (3 : Int) * 10636505815850000000000) * (10636505815850000000000 : Int) = (1077852291229775726271 : Int) * 10636505815850000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G006082P00AtanReduced - ((q11EdgeS005G006082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1077852291229775726271) (10636505815850000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (42546023263400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9055231653117275726271 : Int) * (3 : Int) * (42546023263400000000000 : Int) = (27165694959351827178813 : Int) * 10636505815850000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G006082P00AtanReduced * ((q11EdgeS005G006082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (27165694959351827178813) (42546023263400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (42546023263400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (42546023263400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 42546023263400000000000 + (27165694959351827178813 : Int) * 1) * (42546023263400000000000 : Int) = (69711718222751827178813 : Int) * 1 * 42546023263400000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G006082P00AtanReduced * ((q11EdgeS005G006082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (69711718222751827178813) (42546023263400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10636505815850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (42546023263400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (69711718222751827178813 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (69711718222751827178813 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1077852291229775726271 : Int) * 42546023263400000000000 * (69711718222751827178813 : Int) = (4311409164919102905084 : Int) * 10636505815850000000000 * (69711718222751827178813 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G006082P00AtanReduced - ((q11EdgeS005G006082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G006082P00AtanReduced * ((q11EdgeS005G006082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4311409164919102905084) (69711718222751827178813) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G006082P00AtanRatio = N3.frac (4311409164919102905084) (69711718222751827178813) := by simp only [q11EdgeS005G006082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (69711718222751827178813 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (69711718222751827178813 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (4311409164919102905084 : Int) * 69711718222751827178813 = (4311409164919102905084 : Int) * 69711718222751827178813 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G006082P00AtanReduced - ((q11EdgeS005G006082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G006082P00AtanReduced * ((q11EdgeS005G006082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G006082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G006082P00AtanDown_exact : rdn q11EdgeS005G006082P00AtanRatio = q11EdgeS005G006082P00AtanDown := by
  have hBridge1 : q11EdgeS005G006082P00AtanRatio = N3.frac (4311409164919102905084) (69711718222751827178813) := by simp only [q11EdgeS005G006082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (69711718222751827178813 : Nat) := by decide +kernel
  have hInt3 : (68000683813 : Int) * 69711718222751827178813 ≤ (4311409164919102905084 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (4311409164919102905084 : Int) * 1099511627776 < ((68000683813 : Int)+1) * 69711718222751827178813 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G006082P00AtanRatio) = N3.frac (68000683813) 1099511627776 := root129_rdn_cert (68000683813 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G006082P00AtanDown = N3.frac (68000683813) (1099511627776) := by simp only [q11EdgeS005G006082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (68000683813 : Int) * 1099511627776 = (68000683813 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G006082P00AtanRatio) = q11EdgeS005G006082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G006082P00AtanUp_exact : rup q11EdgeS005G006082P00AtanRatio = q11EdgeS005G006082P00AtanUp := by
  have hBridge1 : q11EdgeS005G006082P00AtanRatio = N3.frac (4311409164919102905084) (69711718222751827178813) := by simp only [q11EdgeS005G006082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (69711718222751827178813 : Nat) := by decide +kernel
  have hInt3 : ((68000683814 : Int)-1) * 69711718222751827178813 < (4311409164919102905084 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (4311409164919102905084 : Int) * 1099511627776 ≤ (68000683814 : Int) * 69711718222751827178813 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G006082P00AtanRatio) = N3.frac (68000683814) 1099511627776 := root129_rup_cert (68000683814 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G006082P00AtanUp = N3.frac (34000341907) (549755813888) := by simp only [q11EdgeS005G006082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (68000683814 : Int) * 549755813888 = (34000341907 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G006082P00AtanRatio) = q11EdgeS005G006082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G006082P00AtanH0 : Rat := ((8936113999081515635604145961429339125702339167668275153014842044633574256274872345014933275269029316694286164454270294178013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G006082P00AtanH1 : Rat := ((2461418594305179222603766020053078864440345835788329213921260484367584730990922131079512931403006683 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G006082P00AtanH2 : Rat := ((1221089667670944587534274525346444565502778627503814264193933352461764068013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G006082P00AtanH3 : Rat := ((144259564899381233506921060805018096391422987155279 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G006082P00AtanH4 : Rat := ((13256567178769600519797215 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G006082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G006082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G006082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G006082P00AtanP1 : Rat := ((4624092999035600218969 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G006082P00AtanP2 : Rat := ((21382236063730051447596107171652640747422961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G006082P00AtanP3 : Rat := ((98873448086020661010654613022532724184003466532165388234058347209 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G006082P00AtanP4 : Rat := ((457200019085078004750802649964385224213280541295035385298826327589503463175162630007521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G006082P00AtanP5 : Rat := ((2114135407410252007929135029340535511240913407858764466645500450872745010715412277339224791075932677716865849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G006082P00AtanP6 : Rat := ((9775958736419022714124726773996978975719284795512841229236767670170379956910975842578526632917845331680899157015714082208798089681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G006082P00AtanH6_exact : hsum (-q11EdgeS005G006082P00AtanDown ^ 2) 6 0 = q11EdgeS005G006082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G006082P00AtanDown = N3.frac (68000683813) (1099511627776) := by simp only [q11EdgeS005G006082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68000683813 : Int) * (68000683813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4624092999035600218969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanDown) = N3.frac (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P00AtanDown ^ 2) = (q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanDown) := pow_two q11EdgeS005G006082P00AtanDown
  have hBridge8 : (q11EdgeS005G006082P00AtanDown ^ 2) = N3.frac (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P00AtanDown ^ 2)) = N3.frac (-4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G006082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G006082P00AtanH5_exact : hsum (-q11EdgeS005G006082P00AtanDown ^ 2) 5 1 = q11EdgeS005G006082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G006082P00AtanDown = N3.frac (68000683813) (1099511627776) := by simp only [q11EdgeS005G006082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68000683813 : Int) * (68000683813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4624092999035600218969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanDown) = N3.frac (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P00AtanDown ^ 2) = (q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanDown) := pow_two q11EdgeS005G006082P00AtanDown
  have hBridge8 : (q11EdgeS005G006082P00AtanDown ^ 2) = N3.frac (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P00AtanDown ^ 2)) = N3.frac (-4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4624092999035600218969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P00AtanDown ^ 2)) * q11EdgeS005G006082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G006082P00AtanDown ^ 2)) * q11EdgeS005G006082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G006082P00AtanDown ^ 2)) * q11EdgeS005G006082P00AtanH6)) = q11EdgeS005G006082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P00AtanDown ^ 2) 5 0 q11EdgeS005G006082P00AtanH6 q11EdgeS005G006082P00AtanH5 q11EdgeS005G006082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b2623b5b3db5c270 : q11EdgeS005G006082P00AtanH4 = N3.frac (13256567178769600519797215) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G006082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P00AtanH4_exact : hsum (-q11EdgeS005G006082P00AtanDown ^ 2) 4 2 = q11EdgeS005G006082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G006082P00AtanDown = N3.frac (68000683813) (1099511627776) := by simp only [q11EdgeS005G006082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68000683813 : Int) * (68000683813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4624092999035600218969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanDown) = N3.frac (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P00AtanDown ^ 2) = (q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanDown) := pow_two q11EdgeS005G006082P00AtanDown
  have hBridge8 : (q11EdgeS005G006082P00AtanDown ^ 2) = N3.frac (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P00AtanDown ^ 2)) = N3.frac (-4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P00AtanH4 = N3.frac (13256567178769600519797215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b2623b5b3db5c270
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4624092999035600218969 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4624092999035600218969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P00AtanDown ^ 2)) * q11EdgeS005G006082P00AtanH5) = N3.frac (-4624092999035600218969) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4624092999035600218969 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13256567178769600519797215 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G006082P00AtanDown ^ 2)) * q11EdgeS005G006082P00AtanH5)) = N3.frac (13256567178769600519797215) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13256567178769600519797215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13256567178769600519797215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G006082P00AtanDown ^ 2)) * q11EdgeS005G006082P00AtanH5)) = q11EdgeS005G006082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P00AtanDown ^ 2) 4 1 q11EdgeS005G006082P00AtanH5 q11EdgeS005G006082P00AtanH4 q11EdgeS005G006082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5eebd88a46141589 : q11EdgeS005G006082P00AtanH3 = N3.frac (144259564899381233506921060805018096391422987155279) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G006082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P00AtanH3_exact : hsum (-q11EdgeS005G006082P00AtanDown ^ 2) 3 3 = q11EdgeS005G006082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G006082P00AtanDown = N3.frac (68000683813) (1099511627776) := by simp only [q11EdgeS005G006082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68000683813 : Int) * (68000683813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4624092999035600218969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanDown) = N3.frac (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P00AtanDown ^ 2) = (q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanDown) := pow_two q11EdgeS005G006082P00AtanDown
  have hBridge8 : (q11EdgeS005G006082P00AtanDown ^ 2) = N3.frac (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P00AtanDown ^ 2)) = N3.frac (-4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P00AtanH3 = N3.frac (144259564899381233506921060805018096391422987155279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5eebd88a46141589
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P00AtanH4 = N3.frac (13256567178769600519797215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b2623b5b3db5c270
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4624092999035600218969 : Int) * (13256567178769600519797215 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-61299599482593627891962519127703222073476371335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P00AtanDown ^ 2)) * q11EdgeS005G006082P00AtanH4) = N3.frac (-61299599482593627891962519127703222073476371335) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-61299599482593627891962519127703222073476371335 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144259564899381233506921060805018096391422987155279 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G006082P00AtanDown ^ 2)) * q11EdgeS005G006082P00AtanH4)) = N3.frac (144259564899381233506921060805018096391422987155279) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144259564899381233506921060805018096391422987155279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144259564899381233506921060805018096391422987155279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G006082P00AtanDown ^ 2)) * q11EdgeS005G006082P00AtanH4)) = q11EdgeS005G006082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P00AtanDown ^ 2) 3 2 q11EdgeS005G006082P00AtanH4 q11EdgeS005G006082P00AtanH3 q11EdgeS005G006082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_214c44dbe42c089d : q11EdgeS005G006082P00AtanH2 = N3.frac (1221089667670944587534274525346444565502778627503814264193933352461764068013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G006082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P00AtanH2_exact : hsum (-q11EdgeS005G006082P00AtanDown ^ 2) 2 4 = q11EdgeS005G006082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G006082P00AtanDown = N3.frac (68000683813) (1099511627776) := by simp only [q11EdgeS005G006082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68000683813 : Int) * (68000683813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4624092999035600218969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanDown) = N3.frac (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P00AtanDown ^ 2) = (q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanDown) := pow_two q11EdgeS005G006082P00AtanDown
  have hBridge8 : (q11EdgeS005G006082P00AtanDown ^ 2) = N3.frac (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P00AtanDown ^ 2)) = N3.frac (-4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P00AtanH2 = N3.frac (1221089667670944587534274525346444565502778627503814264193933352461764068013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_214c44dbe42c089d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P00AtanH3 = N3.frac (144259564899381233506921060805018096391422987155279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5eebd88a46141589
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4624092999035600218969 : Int) * (144259564899381233506921060805018096391422987155279 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-667069644095150573390128533679593193133542606197934756867949006804287351 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P00AtanDown ^ 2)) * q11EdgeS005G006082P00AtanH3) = N3.frac (-667069644095150573390128533679593193133542606197934756867949006804287351) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-667069644095150573390128533679593193133542606197934756867949006804287351 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221089667670944587534274525346444565502778627503814264193933352461764068013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G006082P00AtanDown ^ 2)) * q11EdgeS005G006082P00AtanH3)) = N3.frac (1221089667670944587534274525346444565502778627503814264193933352461764068013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221089667670944587534274525346444565502778627503814264193933352461764068013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221089667670944587534274525346444565502778627503814264193933352461764068013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G006082P00AtanDown ^ 2)) * q11EdgeS005G006082P00AtanH3)) = q11EdgeS005G006082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P00AtanDown ^ 2) 2 3 q11EdgeS005G006082P00AtanH3 q11EdgeS005G006082P00AtanH2 q11EdgeS005G006082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_069527e5af6d0862 : q11EdgeS005G006082P00AtanH1 = N3.frac (2461418594305179222603766020053078864440345835788329213921260484367584730990922131079512931403006683) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G006082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P00AtanH1_exact : hsum (-q11EdgeS005G006082P00AtanDown ^ 2) 1 5 = q11EdgeS005G006082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G006082P00AtanDown = N3.frac (68000683813) (1099511627776) := by simp only [q11EdgeS005G006082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68000683813 : Int) * (68000683813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4624092999035600218969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanDown) = N3.frac (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P00AtanDown ^ 2) = (q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanDown) := pow_two q11EdgeS005G006082P00AtanDown
  have hBridge8 : (q11EdgeS005G006082P00AtanDown ^ 2) = N3.frac (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P00AtanDown ^ 2)) = N3.frac (-4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P00AtanH1 = N3.frac (2461418594305179222603766020053078864440345835788329213921260484367584730990922131079512931403006683) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_069527e5af6d0862
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P00AtanH2 = N3.frac (1221089667670944587534274525346444565502778627503814264193933352461764068013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_214c44dbe42c089d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4624092999035600218969 : Int) * (1221089667670944587534274525346444565502778627503814264193933352461764068013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-5646432183471922562484050572753827925777887533604735367572572667079052285717704197008279008738597 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P00AtanDown ^ 2)) * q11EdgeS005G006082P00AtanH2) = N3.frac (-5646432183471922562484050572753827925777887533604735367572572667079052285717704197008279008738597) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-5646432183471922562484050572753827925777887533604735367572572667079052285717704197008279008738597 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461418594305179222603766020053078864440345835788329213921260484367584730990922131079512931403006683 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G006082P00AtanDown ^ 2)) * q11EdgeS005G006082P00AtanH2)) = N3.frac (2461418594305179222603766020053078864440345835788329213921260484367584730990922131079512931403006683) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461418594305179222603766020053078864440345835788329213921260484367584730990922131079512931403006683 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461418594305179222603766020053078864440345835788329213921260484367584730990922131079512931403006683 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G006082P00AtanDown ^ 2)) * q11EdgeS005G006082P00AtanH2)) = q11EdgeS005G006082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P00AtanDown ^ 2) 1 4 q11EdgeS005G006082P00AtanH2 q11EdgeS005G006082P00AtanH1 q11EdgeS005G006082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_67e3fd739f636c7b : q11EdgeS005G006082P00AtanH0 = N3.frac (8936113999081515635604145961429339125702339167668275153014842044633574256274872345014933275269029316694286164454270294178013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G006082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P00AtanH0_exact : hsum (-q11EdgeS005G006082P00AtanDown ^ 2) 0 6 = q11EdgeS005G006082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G006082P00AtanDown = N3.frac (68000683813) (1099511627776) := by simp only [q11EdgeS005G006082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68000683813 : Int) * (68000683813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4624092999035600218969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanDown) = N3.frac (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082P00AtanDown ^ 2) = (q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanDown) := pow_two q11EdgeS005G006082P00AtanDown
  have hBridge8 : (q11EdgeS005G006082P00AtanDown ^ 2) = N3.frac (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082P00AtanDown ^ 2)) = N3.frac (-4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082P00AtanH0 = N3.frac (8936113999081515635604145961429339125702339167668275153014842044633574256274872345014933275269029316694286164454270294178013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_67e3fd739f636c7b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G006082P00AtanH1 = N3.frac (2461418594305179222603766020053078864440345835788329213921260484367584730990922131079512931403006683) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_069527e5af6d0862
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4624092999035600218969 : Int) * (2461418594305179222603766020053078864440345835788329213921260484367584730990922131079512931403006683 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-11381828489622627553613969561097018850091404484984318943392625779769754013482394376787873846648269231118326431299770369827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G006082P00AtanDown ^ 2)) * q11EdgeS005G006082P00AtanH1) = N3.frac (-11381828489622627553613969561097018850091404484984318943392625779769754013482394376787873846648269231118326431299770369827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-11381828489622627553613969561097018850091404484984318943392625779769754013482394376787873846648269231118326431299770369827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8936113999081515635604145961429339125702339167668275153014842044633574256274872345014933275269029316694286164454270294178013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G006082P00AtanDown ^ 2)) * q11EdgeS005G006082P00AtanH1)) = N3.frac (8936113999081515635604145961429339125702339167668275153014842044633574256274872345014933275269029316694286164454270294178013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8936113999081515635604145961429339125702339167668275153014842044633574256274872345014933275269029316694286164454270294178013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8936113999081515635604145961429339125702339167668275153014842044633574256274872345014933275269029316694286164454270294178013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G006082P00AtanDown ^ 2)) * q11EdgeS005G006082P00AtanH1)) = q11EdgeS005G006082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G006082P00AtanDown ^ 2) 0 5 q11EdgeS005G006082P00AtanH1 q11EdgeS005G006082P00AtanH0 q11EdgeS005G006082P00AtanH1_exact hBridge33
theorem q11EdgeS005G006082P00AtanP0_exact : (q11EdgeS005G006082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G006082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G006082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G006082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ae834c08c3110f95 : q11EdgeS005G006082P00AtanP1 = N3.frac (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G006082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P00AtanP1_exact : (q11EdgeS005G006082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G006082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G006082P00AtanP1 = N3.frac (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ae834c08c3110f95
  have hBridge2 : q11EdgeS005G006082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G006082P00AtanDown = N3.frac (68000683813) (1099511627776) := by simp only [q11EdgeS005G006082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68000683813 : Int) * (68000683813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4624092999035600218969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanDown) = N3.frac (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P00AtanDown ^ 2) = (q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanDown) := pow_two q11EdgeS005G006082P00AtanDown
  have hBridge10 : (q11EdgeS005G006082P00AtanDown ^ 2) = N3.frac (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4624092999035600218969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4624092999035600218969 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P00AtanP0 * (q11EdgeS005G006082P00AtanDown ^ 2)) = N3.frac (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4624092999035600218969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4624092999035600218969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P00AtanP0 * (q11EdgeS005G006082P00AtanDown ^ 2)) = q11EdgeS005G006082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P00AtanDown ^ 2) 0 q11EdgeS005G006082P00AtanP0 q11EdgeS005G006082P00AtanP1 q11EdgeS005G006082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d51cec651076652c : q11EdgeS005G006082P00AtanP2 = N3.frac (21382236063730051447596107171652640747422961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G006082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P00AtanP2_exact : (q11EdgeS005G006082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G006082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G006082P00AtanP2 = N3.frac (21382236063730051447596107171652640747422961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d51cec651076652c
  have hBridge2 : q11EdgeS005G006082P00AtanP1 = N3.frac (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ae834c08c3110f95
  have hBridge3 : q11EdgeS005G006082P00AtanDown = N3.frac (68000683813) (1099511627776) := by simp only [q11EdgeS005G006082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68000683813 : Int) * (68000683813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4624092999035600218969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanDown) = N3.frac (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P00AtanDown ^ 2) = (q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanDown) := pow_two q11EdgeS005G006082P00AtanDown
  have hBridge10 : (q11EdgeS005G006082P00AtanDown ^ 2) = N3.frac (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4624092999035600218969 : Int) * (4624092999035600218969 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (21382236063730051447596107171652640747422961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P00AtanP1 * (q11EdgeS005G006082P00AtanDown ^ 2)) = N3.frac (21382236063730051447596107171652640747422961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21382236063730051447596107171652640747422961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (21382236063730051447596107171652640747422961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P00AtanP1 * (q11EdgeS005G006082P00AtanDown ^ 2)) = q11EdgeS005G006082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P00AtanDown ^ 2) 1 q11EdgeS005G006082P00AtanP1 q11EdgeS005G006082P00AtanP2 q11EdgeS005G006082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8ffe37fcb8ab8cae : q11EdgeS005G006082P00AtanP3 = N3.frac (98873448086020661010654613022532724184003466532165388234058347209) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G006082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P00AtanP3_exact : (q11EdgeS005G006082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G006082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G006082P00AtanP3 = N3.frac (98873448086020661010654613022532724184003466532165388234058347209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8ffe37fcb8ab8cae
  have hBridge2 : q11EdgeS005G006082P00AtanP2 = N3.frac (21382236063730051447596107171652640747422961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d51cec651076652c
  have hBridge3 : q11EdgeS005G006082P00AtanDown = N3.frac (68000683813) (1099511627776) := by simp only [q11EdgeS005G006082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68000683813 : Int) * (68000683813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4624092999035600218969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanDown) = N3.frac (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P00AtanDown ^ 2) = (q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanDown) := pow_two q11EdgeS005G006082P00AtanDown
  have hBridge10 : (q11EdgeS005G006082P00AtanDown ^ 2) = N3.frac (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21382236063730051447596107171652640747422961 : Int) * (4624092999035600218969 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (98873448086020661010654613022532724184003466532165388234058347209 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P00AtanP2 * (q11EdgeS005G006082P00AtanDown ^ 2)) = N3.frac (98873448086020661010654613022532724184003466532165388234058347209) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (98873448086020661010654613022532724184003466532165388234058347209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (98873448086020661010654613022532724184003466532165388234058347209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P00AtanP2 * (q11EdgeS005G006082P00AtanDown ^ 2)) = q11EdgeS005G006082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P00AtanDown ^ 2) 2 q11EdgeS005G006082P00AtanP2 q11EdgeS005G006082P00AtanP3 q11EdgeS005G006082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_293c4e46ecbf81db : q11EdgeS005G006082P00AtanP4 = N3.frac (457200019085078004750802649964385224213280541295035385298826327589503463175162630007521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G006082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P00AtanP4_exact : (q11EdgeS005G006082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G006082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G006082P00AtanP4 = N3.frac (457200019085078004750802649964385224213280541295035385298826327589503463175162630007521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_293c4e46ecbf81db
  have hBridge2 : q11EdgeS005G006082P00AtanP3 = N3.frac (98873448086020661010654613022532724184003466532165388234058347209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8ffe37fcb8ab8cae
  have hBridge3 : q11EdgeS005G006082P00AtanDown = N3.frac (68000683813) (1099511627776) := by simp only [q11EdgeS005G006082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68000683813 : Int) * (68000683813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4624092999035600218969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanDown) = N3.frac (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P00AtanDown ^ 2) = (q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanDown) := pow_two q11EdgeS005G006082P00AtanDown
  have hBridge10 : (q11EdgeS005G006082P00AtanDown ^ 2) = N3.frac (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (98873448086020661010654613022532724184003466532165388234058347209 : Int) * (4624092999035600218969 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (457200019085078004750802649964385224213280541295035385298826327589503463175162630007521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P00AtanP3 * (q11EdgeS005G006082P00AtanDown ^ 2)) = N3.frac (457200019085078004750802649964385224213280541295035385298826327589503463175162630007521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (457200019085078004750802649964385224213280541295035385298826327589503463175162630007521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (457200019085078004750802649964385224213280541295035385298826327589503463175162630007521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P00AtanP3 * (q11EdgeS005G006082P00AtanDown ^ 2)) = q11EdgeS005G006082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P00AtanDown ^ 2) 3 q11EdgeS005G006082P00AtanP3 q11EdgeS005G006082P00AtanP4 q11EdgeS005G006082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_08345b9f51781515 : q11EdgeS005G006082P00AtanP5 = N3.frac (2114135407410252007929135029340535511240913407858764466645500450872745010715412277339224791075932677716865849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G006082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P00AtanP5_exact : (q11EdgeS005G006082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G006082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G006082P00AtanP5 = N3.frac (2114135407410252007929135029340535511240913407858764466645500450872745010715412277339224791075932677716865849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_08345b9f51781515
  have hBridge2 : q11EdgeS005G006082P00AtanP4 = N3.frac (457200019085078004750802649964385224213280541295035385298826327589503463175162630007521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_293c4e46ecbf81db
  have hBridge3 : q11EdgeS005G006082P00AtanDown = N3.frac (68000683813) (1099511627776) := by simp only [q11EdgeS005G006082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68000683813 : Int) * (68000683813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4624092999035600218969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanDown) = N3.frac (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P00AtanDown ^ 2) = (q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanDown) := pow_two q11EdgeS005G006082P00AtanDown
  have hBridge10 : (q11EdgeS005G006082P00AtanDown ^ 2) = N3.frac (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (457200019085078004750802649964385224213280541295035385298826327589503463175162630007521 : Int) * (4624092999035600218969 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2114135407410252007929135029340535511240913407858764466645500450872745010715412277339224791075932677716865849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P00AtanP4 * (q11EdgeS005G006082P00AtanDown ^ 2)) = N3.frac (2114135407410252007929135029340535511240913407858764466645500450872745010715412277339224791075932677716865849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2114135407410252007929135029340535511240913407858764466645500450872745010715412277339224791075932677716865849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2114135407410252007929135029340535511240913407858764466645500450872745010715412277339224791075932677716865849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P00AtanP4 * (q11EdgeS005G006082P00AtanDown ^ 2)) = q11EdgeS005G006082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P00AtanDown ^ 2) 4 q11EdgeS005G006082P00AtanP4 q11EdgeS005G006082P00AtanP5 q11EdgeS005G006082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_00edf80bad800b04 : q11EdgeS005G006082P00AtanP6 = N3.frac (9775958736419022714124726773996978975719284795512841229236767670170379956910975842578526632917845331680899157015714082208798089681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G006082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P00AtanP6_exact : (q11EdgeS005G006082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G006082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G006082P00AtanP6 = N3.frac (9775958736419022714124726773996978975719284795512841229236767670170379956910975842578526632917845331680899157015714082208798089681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_00edf80bad800b04
  have hBridge2 : q11EdgeS005G006082P00AtanP5 = N3.frac (2114135407410252007929135029340535511240913407858764466645500450872745010715412277339224791075932677716865849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_08345b9f51781515
  have hBridge3 : q11EdgeS005G006082P00AtanDown = N3.frac (68000683813) (1099511627776) := by simp only [q11EdgeS005G006082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68000683813 : Int) * (68000683813 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4624092999035600218969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanDown) = N3.frac (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G006082P00AtanDown ^ 2) = (q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanDown) := pow_two q11EdgeS005G006082P00AtanDown
  have hBridge10 : (q11EdgeS005G006082P00AtanDown ^ 2) = N3.frac (4624092999035600218969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2114135407410252007929135029340535511240913407858764466645500450872745010715412277339224791075932677716865849 : Int) * (4624092999035600218969 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9775958736419022714124726773996978975719284795512841229236767670170379956910975842578526632917845331680899157015714082208798089681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G006082P00AtanP5 * (q11EdgeS005G006082P00AtanDown ^ 2)) = N3.frac (9775958736419022714124726773996978975719284795512841229236767670170379956910975842578526632917845331680899157015714082208798089681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9775958736419022714124726773996978975719284795512841229236767670170379956910975842578526632917845331680899157015714082208798089681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9775958736419022714124726773996978975719284795512841229236767670170379956910975842578526632917845331680899157015714082208798089681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082P00AtanP5 * (q11EdgeS005G006082P00AtanDown ^ 2)) = q11EdgeS005G006082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082P00AtanDown ^ 2) 5 q11EdgeS005G006082P00AtanP5 q11EdgeS005G006082P00AtanP6 q11EdgeS005G006082P00AtanP5_exact hBridge19
def q11EdgeS005G006082P00AtanSeries : QI := ⟨((9550035498303737673944889850924318635347404206478715833677940808929437743001815195326016901253117445265820288097237289341327051675530482635835887486807575640227 : Rat) / (45045 * 2 ^ 520)), ((9550035498444361444262995219850154911871633799558818824527413543757736309703989363340140709283955584691424949868343467209273050207086795175644502370195719833437 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G006082P00AtanShifted : QI := ⟨((10399178480361757183449777314433767340356342418667297289561575925369679173768076585999256663571663493090708711139294572098245800319080531773688949162314611886532088292871575859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10399178480375168111267381167108835998596652081851216592462407490404142690269051333778495383929454616276775816554438900032741931711070329381582863848337538436775341862683076301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G006082P00AtanPositive : QI := ⟨((10399178480361757183449777314433767340356342418667297289561575925369679173768076585999256663571663493090708711139294572098245800319080531773688949162314611886532088292871575859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10399178480375168111267381167108835998596652081851216592462407490404142690269051333778495383929454616276775816554438900032741931711070329381582863848337538436775341862683076301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G006082P00AtanValue : QI := ⟨((775451133883 : Rat) / 1099511627776), ((775451133885 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_71a37261b77165c6 : q11EdgeS005G006082P00AtanSeries.lo = N3.frac (9550035498303737673944889850924318635347404206478715833677940808929437743001815195326016901253117445265820288097237289341327051675530482635835887486807575640227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d42f4d9f6641017 : q11EdgeS005G006082P00AtanSeries.hi = N3.frac (9550035498444361444262995219850154911871633799558818824527413543757736309703989363340140709283955584691424949868343467209273050207086795175644502370195719833437) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P00AtanSeries_exact : atser q11EdgeS005G006082P00AtanRatio = q11EdgeS005G006082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G006082P00AtanRatio q11EdgeS005G006082P00AtanDown q11EdgeS005G006082P00AtanUp q11EdgeS005G006082P00AtanH0 q11EdgeS005G006082P00AtanP6 q11EdgeS005G006082P00AtanSeries
    q11EdgeS005G006082P00AtanDown_exact q11EdgeS005G006082P00AtanUp_exact q11EdgeS005G006082P00AtanH0_exact q11EdgeS005G006082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P00AtanDown = N3.frac (68000683813) (1099511627776) := by simp only [q11EdgeS005G006082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082P00AtanUp = N3.frac (34000341907) (549755813888) := by simp only [q11EdgeS005G006082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G006082P00AtanH0 = N3.frac (8936113999081515635604145961429339125702339167668275153014842044633574256274872345014933275269029316694286164454270294178013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_67e3fd739f636c7b
  have hBridge7 : q11EdgeS005G006082P00AtanP6 = N3.frac (9775958736419022714124726773996978975719284795512841229236767670170379956910975842578526632917845331680899157015714082208798089681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_00edf80bad800b04
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (68000683813 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G006082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (68000683813 : Int) * (8936113999081515635604145961429339125702339167668275153014842044633574256274872345014933275269029316694286164454270294178013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (607661862568465117149533254755057383428434627295095971151246467573266116445004225550298324414861755075955595852795353972037556749603569 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanH0) = N3.frac (607661862568465117149533254755057383428434627295095971151246467573266116445004225550298324414861755075955595852795353972037556749603569) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (68000683813 : Int) * (9775958736419022714124726773996978975719284795512841229236767670170379956910975842578526632917845331680899157015714082208798089681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (664771879004164971461660634403584077545095689626167077610599689653396679287975832460463652188445918004870935387763813976691967543156099033653 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanP6) = N3.frac (664771879004164971461660634403584077545095689626167077610599689653396679287975832460463652188445918004870935387763813976691967543156099033653) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (664771879004164971461660634403584077545095689626167077610599689653396679287975832460463652188445918004870935387763813976691967543156099033653 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (664771879004164971461660634403584077545095689626167077610599689653396679287975832460463652188445918004870935387763813976691967543156099033653 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanP6) / (13 : Rat)) = N3.frac (664771879004164971461660634403584077545095689626167077610599689653396679287975832460463652188445918004870935387763813976691967543156099033653) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((607661862568465117149533254755057383428434627295095971151246467573266116445004225550298324414861755075955595852795353972037556749603569 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (664771879004164971461660634403584077545095689626167077610599689653396679287975832460463652188445918004870935387763813976691967543156099033653 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9550035498303737673944889850924318635347404206478715833677940808929437743001815195326016901253117445265820288097237289341327051675530482635835887486807575640227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanH0) - ((q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanP6) / (13 : Rat))) = N3.frac (9550035498303737673944889850924318635347404206478715833677940808929437743001815195326016901253117445265820288097237289341327051675530482635835887486807575640227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((607661862568465117149533254755057383428434627295095971151246467573266116445004225550298324414861755075955595852795353972037556749603569 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (664771879004164971461660634403584077545095689626167077610599689653396679287975832460463652188445918004870935387763813976691967543156099033653 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9550035498303742280814011349787570864655600623316373221191069918267285584457664493365004366925636396278929954027449063096909288878761341111170961558573878855517 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanH0) + ((q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanP6) / (13 : Rat))) = N3.frac (9550035498303742280814011349787570864655600623316373221191069918267285584457664493365004366925636396278929954027449063096909288878761341111170961558573878855517) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((34000341907 : Int) * 1099511627776 - (68000683813 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G006082P00AtanUp - q11EdgeS005G006082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((9550035498303742280814011349787570864655600623316373221191069918267285584457664493365004366925636396278929954027449063096909288878761341111170961558573878855517 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9550035498444361444262995219850154911871633799558818824527413543757736309703989363340140709283955584691424949868343467209273050207086795175644502370195719833437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanH0) + ((q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G006082P00AtanUp - q11EdgeS005G006082P00AtanDown)) = N3.frac (9550035498444361444262995219850154911871633799558818824527413543757736309703989363340140709283955584691424949868343467209273050207086795175644502370195719833437) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G006082P00AtanSeries.lo = N3.frac (9550035498303737673944889850924318635347404206478715833677940808929437743001815195326016901253117445265820288097237289341327051675530482635835887486807575640227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71a37261b77165c6
  have hBridge52 : q11EdgeS005G006082P00AtanSeries.hi = N3.frac (9550035498444361444262995219850154911871633799558818824527413543757736309703989363340140709283955584691424949868343467209273050207086795175644502370195719833437) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d42f4d9f6641017
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (9550035498303737673944889850924318635347404206478715833677940808929437743001815195326016901253117445265820288097237289341327051675530482635835887486807575640227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9550035498303737673944889850924318635347404206478715833677940808929437743001815195326016901253117445265820288097237289341327051675530482635835887486807575640227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanH0) - ((q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanP6) / (13 : Rat))) = q11EdgeS005G006082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (9550035498444361444262995219850154911871633799558818824527413543757736309703989363340140709283955584691424949868343467209273050207086795175644502370195719833437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9550035498444361444262995219850154911871633799558818824527413543757736309703989363340140709283955584691424949868343467209273050207086795175644502370195719833437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanH0) + ((q11EdgeS005G006082P00AtanDown * q11EdgeS005G006082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G006082P00AtanUp - q11EdgeS005G006082P00AtanDown)) = q11EdgeS005G006082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_298244585532688b : q11EdgeS005G006082P00AtanShifted.lo = N3.frac (10399178480361757183449777314433767340356342418667297289561575925369679173768076585999256663571663493090708711139294572098245800319080531773688949162314611886532088292871575859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_543d3185bf48d7e1 : q11EdgeS005G006082P00AtanShifted.hi = N3.frac (10399178480375168111267381167108835998596652081851216592462407490404142690269051333778495383929454616276775816554438900032741931711070329381582863848337538436775341862683076301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P00AtanShifted_exact : atanS q11EdgeS005G006082P00AtanReduced = q11EdgeS005G006082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G006082P00AtanReduced q11EdgeS005G006082P00AtanRatio q11EdgeS005G006082P00AtanIndex q11EdgeS005G006082P00AtanSeries q11EdgeS005G006082P00AtanShifted
    q11EdgeS005G006082P00AtanIndex_exact q11EdgeS005G006082P00AtanRatio_exact q11EdgeS005G006082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G006082P00AtanSeries.lo = N3.frac (9550035498303737673944889850924318635347404206478715833677940808929437743001815195326016901253117445265820288097237289341327051675530482635835887486807575640227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71a37261b77165c6
  have hBridge9 : q11EdgeS005G006082P00AtanSeries.hi = N3.frac (9550035498444361444262995219850154911871633799558818824527413543757736309703989363340140709283955584691424949868343467209273050207086795175644502370195719833437) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d42f4d9f6641017
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9550035498303737673944889850924318635347404206478715833677940808929437743001815195326016901253117445265820288097237289341327051675530482635835887486807575640227 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10399178480361757183449777314433767340356342418667297289561575925369679173768076585999256663571663493090708711139294572098245800319080531773688949162314611886532088292871575859 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G006082P00AtanSeries.lo) = N3.frac (10399178480361757183449777314433767340356342418667297289561575925369679173768076585999256663571663493090708711139294572098245800319080531773688949162314611886532088292871575859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9550035498444361444262995219850154911871633799558818824527413543757736309703989363340140709283955584691424949868343467209273050207086795175644502370195719833437 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10399178480375168111267381167108835998596652081851216592462407490404142690269051333778495383929454616276775816554438900032741931711070329381582863848337538436775341862683076301 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G006082P00AtanSeries.hi) = N3.frac (10399178480375168111267381167108835998596652081851216592462407490404142690269051333778495383929454616276775816554438900032741931711070329381582863848337538436775341862683076301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G006082P00AtanShifted.lo = N3.frac (10399178480361757183449777314433767340356342418667297289561575925369679173768076585999256663571663493090708711139294572098245800319080531773688949162314611886532088292871575859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_298244585532688b
  have hBridge21 : q11EdgeS005G006082P00AtanShifted.hi = N3.frac (10399178480375168111267381167108835998596652081851216592462407490404142690269051333778495383929454616276775816554438900032741931711070329381582863848337538436775341862683076301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_543d3185bf48d7e1
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (10399178480361757183449777314433767340356342418667297289561575925369679173768076585999256663571663493090708711139294572098245800319080531773688949162314611886532088292871575859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10399178480361757183449777314433767340356342418667297289561575925369679173768076585999256663571663493090708711139294572098245800319080531773688949162314611886532088292871575859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G006082P00AtanSeries.lo) = q11EdgeS005G006082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (10399178480375168111267381167108835998596652081851216592462407490404142690269051333778495383929454616276775816554438900032741931711070329381582863848337538436775341862683076301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10399178480375168111267381167108835998596652081851216592462407490404142690269051333778495383929454616276775816554438900032741931711070329381582863848337538436775341862683076301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G006082P00AtanSeries.hi) = q11EdgeS005G006082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G006082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b89d057e3ee21965 : q11EdgeS005G006082P00AtanPositive.lo = N3.frac (10399178480361757183449777314433767340356342418667297289561575925369679173768076585999256663571663493090708711139294572098245800319080531773688949162314611886532088292871575859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f642a1960c5d5b04 : q11EdgeS005G006082P00AtanPositive.hi = N3.frac (10399178480375168111267381167108835998596652081851216592462407490404142690269051333778495383929454616276775816554438900032741931711070329381582863848337538436775341862683076301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G006082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082P00AtanPositive_exact : atanP q11EdgeS005G006082P00AtanMagnitude = q11EdgeS005G006082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G006082P00AtanMagnitude q11EdgeS005G006082P00AtanReduced q11EdgeS005G006082P00AtanShifted q11EdgeS005G006082P00AtanPositive
    q11EdgeS005G006082P00AtanReduced_exact q11EdgeS005G006082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P00AtanMagnitude = N3.frac (9055231653117275726271) (10636505815850000000000) := by simp only [q11EdgeS005G006082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (9055231653117275726271 : Int) * 1 ≤ (1 : Int) * 10636505815850000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G006082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082P00AtanShifted.lo = N3.frac (10399178480361757183449777314433767340356342418667297289561575925369679173768076585999256663571663493090708711139294572098245800319080531773688949162314611886532088292871575859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_298244585532688b
  have hBridge10 : q11EdgeS005G006082P00AtanShifted.hi = N3.frac (10399178480375168111267381167108835998596652081851216592462407490404142690269051333778495383929454616276775816554438900032741931711070329381582863848337538436775341862683076301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_543d3185bf48d7e1
  have hBridge11 : q11EdgeS005G006082P00AtanPositive.lo = N3.frac (10399178480361757183449777314433767340356342418667297289561575925369679173768076585999256663571663493090708711139294572098245800319080531773688949162314611886532088292871575859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b89d057e3ee21965
  have hBridge12 : q11EdgeS005G006082P00AtanPositive.hi = N3.frac (10399178480375168111267381167108835998596652081851216592462407490404142690269051333778495383929454616276775816554438900032741931711070329381582863848337538436775341862683076301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f642a1960c5d5b04
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (10399178480361757183449777314433767340356342418667297289561575925369679173768076585999256663571663493090708711139294572098245800319080531773688949162314611886532088292871575859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10399178480361757183449777314433767340356342418667297289561575925369679173768076585999256663571663493090708711139294572098245800319080531773688949162314611886532088292871575859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G006082P00AtanShifted.lo = q11EdgeS005G006082P00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (10399178480375168111267381167108835998596652081851216592462407490404142690269051333778495383929454616276775816554438900032741931711070329381582863848337538436775341862683076301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10399178480375168111267381167108835998596652081851216592462407490404142690269051333778495383929454616276775816554438900032741931711070329381582863848337538436775341862683076301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G006082P00AtanShifted.hi = q11EdgeS005G006082P00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G006082P00AtanValue_exact : atanI q11EdgeS005G006082P00AtanArgument = q11EdgeS005G006082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G006082P00AtanArgument q11EdgeS005G006082P00AtanMagnitude q11EdgeS005G006082P00AtanPositive q11EdgeS005G006082P00AtanValue
    q11EdgeS005G006082P00AtanMagnitude_exact q11EdgeS005G006082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P00AtanArgument = N3.frac (9055231653117275726271) (10636505815850000000000) := by simp only [q11EdgeS005G006082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (10636505815850000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 10636505815850000000000 ≤ (9055231653117275726271 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G006082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082P00AtanPositive.lo = N3.frac (10399178480361757183449777314433767340356342418667297289561575925369679173768076585999256663571663493090708711139294572098245800319080531773688949162314611886532088292871575859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b89d057e3ee21965
  have hBridge10 : q11EdgeS005G006082P00AtanPositive.hi = N3.frac (10399178480375168111267381167108835998596652081851216592462407490404142690269051333778495383929454616276775816554438900032741931711070329381582863848337538436775341862683076301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f642a1960c5d5b04
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (775451133883 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (10399178480361757183449777314433767340356342418667297289561575925369679173768076585999256663571663493090708711139294572098245800319080531773688949162314611886532088292871575859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4681675804193522810815434170250104390191626804692096825641107962286890615063825099799599715544732282532406589248481075602513411675934690614129236059117074551779390051355459584 rfl
  have hInt13 : (10399178480361757183449777314433767340356342418667297289561575925369679173768076585999256663571663493090708711139294572098245800319080531773688949162314611886532088292871575859 : Int) * 1099511627776 < ((775451133883 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10063312189074648242658978819109815990968237291708888518586378005302144070841031432672090415337302993353762479404113264258505720435006062394589116467227117448220609948644540415 rfl
  have hBridge14 : (rdn q11EdgeS005G006082P00AtanPositive.lo) = N3.frac (775451133883) 1099511627776 := root129_rdn_cert (775451133883 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((775451133885 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (10399178480375168111267381167108835998596652081851216592462407490404142690269051333778495383929454616276775816554438900032741931711070329381582863848337538436775341862683076301 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4682158885645403040034653615253297554685174308211624256458208561569636750580775086010096562778675405220161769827276064922969375005223061159350810446020863857545094519718936575 rfl
  have hInt17 : (10399178480375168111267381167108835998596652081851216592462407490404142690269051333778495383929454616276775816554438900032741931711070329381582863848337538436775341862683076301 : Int) * 1099511627776 ≤ (775451133885 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10062829107622768013439759374106622826474689788189361087769277406019397935324081446461593568103359870666007298825318274938049757105717691849367542080323328142454905480281063424 rfl
  have hBridge18 : (rup q11EdgeS005G006082P00AtanPositive.hi) = N3.frac (775451133885) 1099511627776 := root129_rup_cert (775451133885 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G006082P00AtanValue.lo = N3.frac (775451133883) (1099511627776) := by simp only [q11EdgeS005G006082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G006082P00AtanValue.hi = N3.frac (775451133885) (1099511627776) := by simp only [q11EdgeS005G006082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (775451133883 : Int) * 1099511627776 = (775451133883 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G006082P00AtanPositive.lo) = q11EdgeS005G006082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (775451133885 : Int) * 1099511627776 = (775451133885 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G006082P00AtanPositive.hi) = q11EdgeS005G006082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G006082P00 : EV := ⟨⟨((249759382121 : Rat) / 1099511627776), ((249759382125 : Rat) / 1099511627776)⟩, ⟨((111391174921 : Rat) / 274877906944), ((445564699685 : Rat) / 1099511627776)⟩, ⟨((775451133883 : Rat) / 1099511627776), ((775451133885 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G006082P00AtU_exact : edge q11EdgeS005G006082P00U q11EdgeS005G006082Y = q11EdgeS005G006082P00 := by
  refine q11Edge082_exact q11EdgeS005G006082P00U q11EdgeS005G006082Y q11EdgeS005G006082P00LogArgument q11EdgeS005G006082P00AtanArgument q11EdgeS005G006082P00LogValue q11EdgeS005G006082P00AtanValue q11EdgeS005G006082P00
    q11EdgeS005G006082P00LogArgument_exact q11EdgeS005G006082P00AtanArgument_exact q11EdgeS005G006082P00LogValue_exact q11EdgeS005G006082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G006082P00U = N3.frac (9055231653117275726271) (9314763485464078645000) := by simp only [q11EdgeS005G006082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G006082Y = N3.frac (2127301163170000000) (1862952697092815729) := by simp only [q11EdgeS005G006082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (9314763485464078645000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 9314763485464078645000 ≤ (9055231653117275726271 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G006082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1862952697092815729 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1862952697092815729 ≤ (2127301163170000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G006082P00LogValue.lo = N3.frac (111391174921) (137438953472) := by simp only [q11EdgeS005G006082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G006082P00LogValue.hi = N3.frac (445564699685) (549755813888) := by simp only [q11EdgeS005G006082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (111391174921 : Int) * (274877906944 : Int) = (111391174921 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P00LogValue.lo) = N3.frac (111391174921) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (445564699685 : Int) * (1099511627776 : Int) = (445564699685 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P00LogValue.hi) = N3.frac (445564699685) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G006082P00AtanValue.lo = N3.frac (775451133883) (1099511627776) := by simp only [q11EdgeS005G006082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G006082P00AtanValue.hi = N3.frac (775451133885) (1099511627776) := by simp only [q11EdgeS005G006082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((111391174921 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-163486732023 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P00LogValue.lo) - (1 : Rat)) = N3.frac (-163486732023) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2560422690562764106435007610880000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (9055231653117275726271 : Int) * (-163486732023 : Int) * (2560422690562764106435007610880000 : Int) = (-1480410230679371349252669678076233 : Int) * 9314763485464078645000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P00LogValue.lo) - (1 : Rat))) = N3.frac (-1480410230679371349252669678076233) (2560422690562764106435007610880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2127301163170000000 : Int) * (775451133883 : Int) * (16002641816017275665218797568 : Int) = (12887641399146885146008671875 : Int) * 1862952697092815729 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G006082Y * q11EdgeS005G006082P00AtanValue.lo) = N3.frac (12887641399146885146008671875) (16002641816017275665218797568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2560422690562764106435007610880000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2560422690562764106435007610880000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-1480410230679371349252669678076233 : Int) * 16002641816017275665218797568 + (12887641399146885146008671875 : Int) * 2560422690562764106435007610880000) * (2560422690562764106435007610880000 : Int) = (581612393184130274108717821923767 : Int) * 2560422690562764106435007610880000 * 16002641816017275665218797568 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P00AtanValue.lo)) = N3.frac (581612393184130274108717821923767) (2560422690562764106435007610880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((445564699685 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-653946928091 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P00LogValue.hi) - (1 : Rat)) = N3.frac (-653946928091) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (10241690762251056425740030443520000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (9055231653117275726271 : Int) * (-653946928091 : Int) * (10241690762251056425740030443520000 : Int) = (-5921640922708430165357561436578661 : Int) * 9314763485464078645000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P00LogValue.hi) - (1 : Rat))) = N3.frac (-5921640922708430165357561436578661) (10241690762251056425740030443520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2127301163170000000 : Int) * (775451133885 : Int) * (16002641816017275665218797568 : Int) = (12887641399180124226683203125 : Int) * 1862952697092815729 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G006082Y * q11EdgeS005G006082P00AtanValue.hi) = N3.frac (12887641399180124226683203125) (16002641816017275665218797568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10241690762251056425740030443520000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (10241690762251056425740030443520000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-5921640922708430165357561436578661 : Int) * 16002641816017275665218797568 + (12887641399180124226683203125 : Int) * 10241690762251056425740030443520000) * (10241690762251056425740030443520000 : Int) = (2326449572766849339719688563421339 : Int) * 10241690762251056425740030443520000 * 16002641816017275665218797568 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P00AtanValue.hi)) = N3.frac (2326449572766849339719688563421339) (10241690762251056425740030443520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2560422690562764106435007610880000 : Nat) := by decide +kernel
  have hInt79 : (249759382121 : Int) * 2560422690562764106435007610880000 ≤ (581612393184130274108717821923767 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (581612393184130274108717821923767 : Int) * 1099511627776 < ((249759382121 : Int)+1) * 2560422690562764106435007610880000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P00AtanValue.lo))) = N3.frac (249759382121) 1099511627776 := root129_rdn_cert (249759382121 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10241690762251056425740030443520000 : Nat) := by decide +kernel
  have hInt83 : ((249759382125 : Int)-1) * 10241690762251056425740030443520000 < (2326449572766849339719688563421339 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (2326449572766849339719688563421339 : Int) * 1099511627776 ≤ (249759382125 : Int) * 10241690762251056425740030443520000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P00AtanValue.hi))) = N3.frac (249759382125) 1099511627776 := root129_rup_cert (249759382125 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G006082P00.g.lo = N3.frac (249759382121) (1099511627776) := by simp only [q11EdgeS005G006082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (249759382121 : Int) * 1099511627776 = (249759382121 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P00AtanValue.lo))) = q11EdgeS005G006082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G006082P00.g.hi = N3.frac (249759382125) (1099511627776) := by simp only [q11EdgeS005G006082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (249759382125 : Int) * 1099511627776 = (249759382125 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G006082Y * q11EdgeS005G006082P00AtanValue.hi))) = q11EdgeS005G006082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G006082P00.l.lo = N3.frac (111391174921) (274877906944) := by simp only [q11EdgeS005G006082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (111391174921 : Int) * 274877906944 = (111391174921 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P00LogValue.lo) = q11EdgeS005G006082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G006082P00.l.hi = N3.frac (445564699685) (1099511627776) := by simp only [q11EdgeS005G006082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (445564699685 : Int) * 1099511627776 = (445564699685 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G006082P00LogValue.hi) = q11EdgeS005G006082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G006082P00.a.lo = N3.frac (775451133883) (1099511627776) := by simp only [q11EdgeS005G006082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (775451133883 : Int) * 1099511627776 = (775451133883 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G006082P00AtanValue.lo = q11EdgeS005G006082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G006082P00.a.hi = N3.frac (775451133885) (1099511627776) := by simp only [q11EdgeS005G006082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (775451133885 : Int) * 1099511627776 = (775451133885 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G006082P00AtanValue.hi = q11EdgeS005G006082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G006082P00_exact : edge (q11EdgeS005G006082X - pinnedEdge 0) q11EdgeS005G006082Y = q11EdgeS005G006082P00 := by
  rw [q11EdgeS005G006082P00U_exact]
  exact q11EdgeS005G006082P00AtU_exact

end Li2Lean.P0.Q11Data
end
