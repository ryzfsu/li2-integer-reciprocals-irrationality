/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G005.Coordinates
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

def q11EdgeS005G005082E0U : Rat := ((457792355160111760601 : Rat) / 356375797868763245000)
def q11EdgeS005G005082E0LogArgument : Rat := ((373583904763758171543991786592751935881201 : Rat) / 127003709306597597437112105862930025000000)
def q11EdgeS005G005082E0AtanArgument : Rat := ((457792355160111760601 : Rat) / 404981560470000000000)
theorem q11EdgeS005G005082E0U_exact : q11EdgeS005G005082X = q11EdgeS005G005082E0U := by
  have hBridge1 : q11EdgeS005G005082X = N3.frac (457792355160111760601) (356375797868763245000) := by simp only [q11EdgeS005G005082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082E0U = N3.frac (457792355160111760601) (356375797868763245000) := by simp only [q11EdgeS005G005082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (457792355160111760601 : Int) * 356375797868763245000 = (457792355160111760601 : Int) * 356375797868763245000 := by decide +kernel
  have hBridge6 : q11EdgeS005G005082X = q11EdgeS005G005082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G005082E0LogArgument_exact : q11EdgeS005G005082E0U ^ 2 + q11EdgeS005G005082Y ^ 2 = q11EdgeS005G005082E0LogArgument := by
  have hBridge1 : q11EdgeS005G005082E0U = N3.frac (457792355160111760601) (356375797868763245000) := by simp only [q11EdgeS005G005082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (457792355160111760601 : Int) * (457792355160111760601 : Int) * (127003709306597597437112105862930025000000 : Int) = (209573840443041904923091786592751935881201 : Int) * 356375797868763245000 * 356375797868763245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082E0U * q11EdgeS005G005082E0U) = N3.frac (209573840443041904923091786592751935881201) (127003709306597597437112105862930025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082E0U ^ 2) = (q11EdgeS005G005082E0U * q11EdgeS005G005082E0U) := pow_two q11EdgeS005G005082E0U
  have hBridge8 : (q11EdgeS005G005082E0U ^ 2) = N3.frac (209573840443041904923091786592751935881201) (127003709306597597437112105862930025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082Y = N3.frac (80996312094000000) (71275159573752649) := by simp only [q11EdgeS005G005082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5080148372263903897484484234517201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (80996312094000000 : Int) * (80996312094000000 : Int) * (5080148372263903897484484234517201 : Int) = (6560402572828650664836000000000000 : Int) * 71275159573752649 * 71275159573752649 := by decide +kernel
  have hBridge14 : (q11EdgeS005G005082Y * q11EdgeS005G005082Y) = N3.frac (6560402572828650664836000000000000) (5080148372263903897484484234517201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G005082Y ^ 2) = (q11EdgeS005G005082Y * q11EdgeS005G005082Y) := pow_two q11EdgeS005G005082Y
  have hBridge16 : (q11EdgeS005G005082Y ^ 2) = N3.frac (6560402572828650664836000000000000) (5080148372263903897484484234517201) := hBridge15.trans hBridge14
  have hInt17 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5080148372263903897484484234517201 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((209573840443041904923091786592751935881201 : Int) * 5080148372263903897484484234517201 + (6560402572828650664836000000000000 : Int) * 127003709306597597437112105862930025000000) * (127003709306597597437112105862930025000000 : Int) = (373583904763758171543991786592751935881201 : Int) * 127003709306597597437112105862930025000000 * 5080148372263903897484484234517201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G005082E0U ^ 2) + (q11EdgeS005G005082Y ^ 2)) = N3.frac (373583904763758171543991786592751935881201) (127003709306597597437112105862930025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G005082E0LogArgument = N3.frac (373583904763758171543991786592751935881201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (373583904763758171543991786592751935881201 : Int) * 127003709306597597437112105862930025000000 = (373583904763758171543991786592751935881201 : Int) * 127003709306597597437112105862930025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G005082E0U ^ 2) + (q11EdgeS005G005082Y ^ 2)) = q11EdgeS005G005082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G005082E0AtanArgument_exact : q11EdgeS005G005082E0U / q11EdgeS005G005082Y = q11EdgeS005G005082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G005082E0U = N3.frac (457792355160111760601) (356375797868763245000) := by simp only [q11EdgeS005G005082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082Y = N3.frac (80996312094000000) (71275159573752649) := by simp only [q11EdgeS005G005082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (80996312094000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (457792355160111760601 : Int) * 71275159573752649 * (404981560470000000000 : Int) = (457792355160111760601 : Int) * 356375797868763245000 * (80996312094000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082E0U / q11EdgeS005G005082Y) = N3.frac (457792355160111760601) (404981560470000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G005082E0AtanArgument = N3.frac (457792355160111760601) (404981560470000000000) := by simp only [q11EdgeS005G005082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (457792355160111760601 : Int) * 404981560470000000000 = (457792355160111760601 : Int) * 404981560470000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G005082E0U / q11EdgeS005G005082Y) = q11EdgeS005G005082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G005082E0LogK : Int := 2
def q11EdgeS005G005082E0LogDown : Rat := ((202139690191 : Rat) / 274877906944)
def q11EdgeS005G005082E0LogUp : Rat := ((808558760765 : Rat) / 1099511627776)
def q11EdgeS005G005082E0LogY : Rat := ((-72738216753 : Rat) / 477017597135)
theorem q11EdgeS005G005082E0LogK_exact : logRed q11EdgeS005G005082E0LogArgument = q11EdgeS005G005082E0LogK := by
  have hBridge1 : q11EdgeS005G005082E0LogArgument = N3.frac (373583904763758171543991786592751935881201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (127003709306597597437112105862930025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (14026179776566128880146057841721599558801 : Int) * 373583904763758171543991786592751935881201 + (-41258283230124728470516080771699263039310 : Int) * 127003709306597597437112105862930025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G005082E0LogArgument.num = (373583904763758171543991786592751935881201 : Int) ∧ q11EdgeS005G005082E0LogArgument.den = (127003709306597597437112105862930025000000 : Nat) := N3.canonical hInt2 (14026179776566128880146057841721599558801) (-41258283230124728470516080771699263039310) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 373583904763758171543991786592751935881201 := by decide +kernel
  have hInt6 : (373583904763758171543991786592751935881201 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 373583904763758171543991786592751935881201 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 127003709306597597437112105862930025000000 := by decide +kernel
  have hInt9 : (127003709306597597437112105862930025000000 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 127003709306597597437112105862930025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (508014837226390389748448423451720100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (373583904763758171543991786592751935881201 : Int) * 1 * (508014837226390389748448423451720100000000 : Int) = (373583904763758171543991786592751935881201 : Int) * 127003709306597597437112105862930025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082E0LogArgument / pow2z (2 : Int)) = N3.frac (373583904763758171543991786592751935881201) (508014837226390389748448423451720100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (508014837226390389748448423451720100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (373583904763758171543991786592751935881201 : Int) * 3 ≤ (4 : Int) * 508014837226390389748448423451720100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G005082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (508014837226390389748448423451720100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 508014837226390389748448423451720100000000 ≤ (373583904763758171543991786592751935881201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G005082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G005082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G005082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 373583904763758171543991786592751935881201 : Int) - (Nat.log2 127003709306597597437112105862930025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G005082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G005082E0LogDown_exact : rdn (q11EdgeS005G005082E0LogArgument / pow2z q11EdgeS005G005082E0LogK) = q11EdgeS005G005082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G005082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G005082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G005082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082E0LogArgument = N3.frac (373583904763758171543991786592751935881201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (508014837226390389748448423451720100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (373583904763758171543991786592751935881201 : Int) * 1 * (508014837226390389748448423451720100000000 : Int) = (373583904763758171543991786592751935881201 : Int) * 127003709306597597437112105862930025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082E0LogArgument / pow2z q11EdgeS005G005082E0LogK) = N3.frac (373583904763758171543991786592751935881201) (508014837226390389748448423451720100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (508014837226390389748448423451720100000000 : Nat) := by decide +kernel
  have hInt17 : (808558760764 : Int) * 508014837226390389748448423451720100000000 ≤ (373583904763758171543991786592751935881201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (373583904763758171543991786592751935881201 : Int) * 1099511627776 < ((808558760764 : Int)+1) * 508014837226390389748448423451720100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G005082E0LogArgument / pow2z q11EdgeS005G005082E0LogK)) = N3.frac (808558760764) 1099511627776 := root129_rdn_cert (808558760764 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G005082E0LogDown = N3.frac (202139690191) (274877906944) := by simp only [q11EdgeS005G005082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (808558760764 : Int) * 274877906944 = (202139690191 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G005082E0LogArgument / pow2z q11EdgeS005G005082E0LogK)) = q11EdgeS005G005082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G005082E0LogUp_exact : rup (q11EdgeS005G005082E0LogArgument / pow2z q11EdgeS005G005082E0LogK) = q11EdgeS005G005082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G005082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G005082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G005082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082E0LogArgument = N3.frac (373583904763758171543991786592751935881201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (508014837226390389748448423451720100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (373583904763758171543991786592751935881201 : Int) * 1 * (508014837226390389748448423451720100000000 : Int) = (373583904763758171543991786592751935881201 : Int) * 127003709306597597437112105862930025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082E0LogArgument / pow2z q11EdgeS005G005082E0LogK) = N3.frac (373583904763758171543991786592751935881201) (508014837226390389748448423451720100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (508014837226390389748448423451720100000000 : Nat) := by decide +kernel
  have hInt17 : ((808558760765 : Int)-1) * 508014837226390389748448423451720100000000 < (373583904763758171543991786592751935881201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (373583904763758171543991786592751935881201 : Int) * 1099511627776 ≤ (808558760765 : Int) * 508014837226390389748448423451720100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G005082E0LogArgument / pow2z q11EdgeS005G005082E0LogK)) = N3.frac (808558760765) 1099511627776 := root129_rup_cert (808558760765 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G005082E0LogUp = N3.frac (808558760765) (1099511627776) := by simp only [q11EdgeS005G005082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (808558760765 : Int) * 1099511627776 = (808558760765 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G005082E0LogArgument / pow2z q11EdgeS005G005082E0LogK)) = q11EdgeS005G005082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G005082E0LogY_exact : logCoordinate q11EdgeS005G005082E0LogDown = q11EdgeS005G005082E0LogY := by
  have hBridge1 : q11EdgeS005G005082E0LogDown = N3.frac (202139690191) (274877906944) := by simp only [q11EdgeS005G005082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((202139690191 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-72738216753 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G005082E0LogDown - (1 : Rat)) = N3.frac (-72738216753) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((202139690191 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (477017597135 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G005082E0LogDown + (1 : Rat)) = N3.frac (477017597135) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (477017597135 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (477017597135 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-72738216753 : Int) * 274877906944 * (477017597135 : Int) = (-72738216753 : Int) * 274877906944 * (477017597135 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G005082E0LogDown - (1 : Rat)) / (q11EdgeS005G005082E0LogDown + (1 : Rat))) = N3.frac (-72738216753) (477017597135) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G005082E0LogDown = ((q11EdgeS005G005082E0LogDown - (1 : Rat)) / (q11EdgeS005G005082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G005082E0LogDown = N3.frac (-72738216753) (477017597135) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G005082E0LogY = N3.frac (-72738216753) (477017597135) := by simp only [q11EdgeS005G005082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (477017597135 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (477017597135 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-72738216753 : Int) * 477017597135 = (-72738216753 : Int) * 477017597135 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G005082E0LogDown = q11EdgeS005G005082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G005082E0LogH0 : Rat := ((47340754851065860993530873932917740151246180958570021612608067792261681512152801682435030226344288391058670519620202268 : Rat) / 46971532455900072830126561189125513917768137980759620624923955371921074322142993113769139175341520422341713808330078125)
def q11EdgeS005G005082E0LogH1 : Rat := ((209355314793723996930547112847484420391042104669498604618976179424942698697370547913148061174381 : Rat) / 619280183653783065770617242551379796420518124364270802626821301826728532005927989970719027734375)
def q11EdgeS005G005082E0LogH2 : Rat := ((184506454131440943810291189849356495733929212159875253616560582643170528 : Rat) / 907187646584604704626146884932062974315569542943190885154108778707078125)
def q11EdgeS005G005082E0LogH3 : Rat := ((580044014153595186574573102262325589809594203767 : Rat) / 3986835593188382950676602900997334659852539098125)
def q11EdgeS005G005082E0LogH4 : Rat := ((2550621301328598451057556 : Rat) / 22527033009668466860614275)
def q11EdgeS005G005082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G005082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G005082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G005082E0LogP1 : Rat := ((5290848176406409863009 : Rat) / 227545787976449160208225)
def q11EdgeS005G005082E0LogP2 : Rat := ((27993074425783032740984324019918994146534081 : Rat) / 51777085625823155203592245467497852725357650625)
def q11EdgeS005G005082E0LogP3 : Rat := ((148107106777663067691968414859201398752696265779056244731359709729 : Rat) / 11781657747852009150988920583533285380721682375885595911092321801390625)
def q11EdgeS005G005082E0LogP4 : Rat := ((783612215807428068216785000369268594699834633369355424282976233302146981941264894514561 : Rat) / 2680866595903822795543797586802509941214364174737103041674551090158997974051636320219562890625)
def q11EdgeS005G005082E0LogP5 : Rat := ((4145973263014516895254456277316509169636183801449368617685884389899490259314974684911529734954579571565774049 : Rat) / 610019902024676270521124171287344336594391402347527540583427991843130835352506404074923885394045719770671607900390625)
def q11EdgeS005G005082E0LogP6 : Rat := ((21935715078050089402638929588490482292717860255265071908351585520809854831318464200717470567431398507933157853697020766887137253441 : Rat) / 138807459287521276438252937401674245948848268097859821747063006395142881167949741689357662811941589364652168646092656542480760008183837890625)
theorem q11EdgeS005G005082E0LogH6_exact : hsum (q11EdgeS005G005082E0LogY ^ 2) 6 0 = q11EdgeS005G005082E0LogH6 := by
  have hBridge1 : q11EdgeS005G005082E0LogY = N3.frac (-72738216753) (477017597135) := by simp only [q11EdgeS005G005082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (477017597135 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (477017597135 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (227545787976449160208225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-72738216753 : Int) * (-72738216753 : Int) * (227545787976449160208225 : Int) = (5290848176406409863009 : Int) * 477017597135 * 477017597135 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogY) = N3.frac (5290848176406409863009) (227545787976449160208225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082E0LogY ^ 2) = (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogY) := pow_two q11EdgeS005G005082E0LogY
  have hBridge8 : (q11EdgeS005G005082E0LogY ^ 2) = N3.frac (5290848176406409863009) (227545787976449160208225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G005082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G005082E0LogH5_exact : hsum (q11EdgeS005G005082E0LogY ^ 2) 5 1 = q11EdgeS005G005082E0LogH5 := by
  have hBridge1 : q11EdgeS005G005082E0LogY = N3.frac (-72738216753) (477017597135) := by simp only [q11EdgeS005G005082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (477017597135 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (477017597135 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (227545787976449160208225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-72738216753 : Int) * (-72738216753 : Int) * (227545787976449160208225 : Int) = (5290848176406409863009 : Int) * 477017597135 * 477017597135 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogY) = N3.frac (5290848176406409863009) (227545787976449160208225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082E0LogY ^ 2) = (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogY) := pow_two q11EdgeS005G005082E0LogY
  have hBridge8 : (q11EdgeS005G005082E0LogY ^ 2) = N3.frac (5290848176406409863009) (227545787976449160208225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (227545787976449160208225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5290848176406409863009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 227545787976449160208225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082E0LogY ^ 2) * q11EdgeS005G005082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G005082E0LogY ^ 2) * q11EdgeS005G005082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G005082E0LogY ^ 2) * q11EdgeS005G005082E0LogH6)) = q11EdgeS005G005082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082E0LogY ^ 2) 5 0 q11EdgeS005G005082E0LogH6 q11EdgeS005G005082E0LogH5 q11EdgeS005G005082E0LogH6_exact hBridge32
theorem q11EdgeS005G005082E0LogH4_exact : hsum (q11EdgeS005G005082E0LogY ^ 2) 4 2 = q11EdgeS005G005082E0LogH4 := by
  have hBridge1 : q11EdgeS005G005082E0LogY = N3.frac (-72738216753) (477017597135) := by simp only [q11EdgeS005G005082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (477017597135 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (477017597135 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (227545787976449160208225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-72738216753 : Int) * (-72738216753 : Int) * (227545787976449160208225 : Int) = (5290848176406409863009 : Int) * 477017597135 * 477017597135 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogY) = N3.frac (5290848176406409863009) (227545787976449160208225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082E0LogY ^ 2) = (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogY) := pow_two q11EdgeS005G005082E0LogY
  have hBridge8 : (q11EdgeS005G005082E0LogY ^ 2) = N3.frac (5290848176406409863009) (227545787976449160208225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082E0LogH4 = N3.frac (2550621301328598451057556) (22527033009668466860614275) := by simp only [q11EdgeS005G005082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (227545787976449160208225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2503003667740940762290475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5290848176406409863009 : Int) * (1 : Int) * (2503003667740940762290475 : Int) = (5290848176406409863009 : Int) * 227545787976449160208225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082E0LogY ^ 2) * q11EdgeS005G005082E0LogH5) = N3.frac (5290848176406409863009) (2503003667740940762290475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2503003667740940762290475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (22527033009668466860614275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2503003667740940762290475 + (5290848176406409863009 : Int) * 9) * (22527033009668466860614275 : Int) = (2550621301328598451057556 : Int) * 9 * 2503003667740940762290475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G005082E0LogY ^ 2) * q11EdgeS005G005082E0LogH5)) = N3.frac (2550621301328598451057556) (22527033009668466860614275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22527033009668466860614275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22527033009668466860614275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2550621301328598451057556 : Int) * 22527033009668466860614275 = (2550621301328598451057556 : Int) * 22527033009668466860614275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G005082E0LogY ^ 2) * q11EdgeS005G005082E0LogH5)) = q11EdgeS005G005082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082E0LogY ^ 2) 4 1 q11EdgeS005G005082E0LogH5 q11EdgeS005G005082E0LogH4 q11EdgeS005G005082E0LogH5_exact hBridge32
theorem q11EdgeS005G005082E0LogH3_exact : hsum (q11EdgeS005G005082E0LogY ^ 2) 3 3 = q11EdgeS005G005082E0LogH3 := by
  have hBridge1 : q11EdgeS005G005082E0LogY = N3.frac (-72738216753) (477017597135) := by simp only [q11EdgeS005G005082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (477017597135 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (477017597135 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (227545787976449160208225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-72738216753 : Int) * (-72738216753 : Int) * (227545787976449160208225 : Int) = (5290848176406409863009 : Int) * 477017597135 * 477017597135 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogY) = N3.frac (5290848176406409863009) (227545787976449160208225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082E0LogY ^ 2) = (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogY) := pow_two q11EdgeS005G005082E0LogY
  have hBridge8 : (q11EdgeS005G005082E0LogY ^ 2) = N3.frac (5290848176406409863009) (227545787976449160208225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082E0LogH3 = N3.frac (580044014153595186574573102262325589809594203767) (3986835593188382950676602900997334659852539098125) := by simp only [q11EdgeS005G005082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082E0LogH4 = N3.frac (2550621301328598451057556) (22527033009668466860614275) := by simp only [q11EdgeS005G005082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (227545787976449160208225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22527033009668466860614275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (569547941884054707239514700142476379978934156875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5290848176406409863009 : Int) * (2550621301328598451057556 : Int) * (569547941884054707239514700142476379978934156875 : Int) = (1499438895648639905008343159978458547237149556 : Int) * 227545787976449160208225 * 22527033009668466860614275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082E0LogY ^ 2) * q11EdgeS005G005082E0LogH4) = N3.frac (1499438895648639905008343159978458547237149556) (569547941884054707239514700142476379978934156875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (569547941884054707239514700142476379978934156875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3986835593188382950676602900997334659852539098125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 569547941884054707239514700142476379978934156875 + (1499438895648639905008343159978458547237149556 : Int) * 7) * (3986835593188382950676602900997334659852539098125 : Int) = (580044014153595186574573102262325589809594203767 : Int) * 7 * 569547941884054707239514700142476379978934156875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G005082E0LogY ^ 2) * q11EdgeS005G005082E0LogH4)) = N3.frac (580044014153595186574573102262325589809594203767) (3986835593188382950676602900997334659852539098125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3986835593188382950676602900997334659852539098125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3986835593188382950676602900997334659852539098125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (580044014153595186574573102262325589809594203767 : Int) * 3986835593188382950676602900997334659852539098125 = (580044014153595186574573102262325589809594203767 : Int) * 3986835593188382950676602900997334659852539098125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G005082E0LogY ^ 2) * q11EdgeS005G005082E0LogH4)) = q11EdgeS005G005082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082E0LogY ^ 2) 3 2 q11EdgeS005G005082E0LogH4 q11EdgeS005G005082E0LogH3 q11EdgeS005G005082E0LogH4_exact hBridge32
theorem q11EdgeS005G005082E0LogH2_exact : hsum (q11EdgeS005G005082E0LogY ^ 2) 2 4 = q11EdgeS005G005082E0LogH2 := by
  have hBridge1 : q11EdgeS005G005082E0LogY = N3.frac (-72738216753) (477017597135) := by simp only [q11EdgeS005G005082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (477017597135 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (477017597135 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (227545787976449160208225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-72738216753 : Int) * (-72738216753 : Int) * (227545787976449160208225 : Int) = (5290848176406409863009 : Int) * 477017597135 * 477017597135 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogY) = N3.frac (5290848176406409863009) (227545787976449160208225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082E0LogY ^ 2) = (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogY) := pow_two q11EdgeS005G005082E0LogY
  have hBridge8 : (q11EdgeS005G005082E0LogY ^ 2) = N3.frac (5290848176406409863009) (227545787976449160208225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082E0LogH2 = N3.frac (184506454131440943810291189849356495733929212159875253616560582643170528) (907187646584604704626146884932062974315569542943190885154108778707078125) := by simp only [q11EdgeS005G005082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082E0LogH3 = N3.frac (580044014153595186574573102262325589809594203767) (3986835593188382950676602900997334659852539098125) := by simp only [q11EdgeS005G005082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (227545787976449160208225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3986835593188382950676602900997334659852539098125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (907187646584604704626146884932062974315569542943190885154108778707078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5290848176406409863009 : Int) * (580044014153595186574573102262325589809594203767 : Int) * (907187646584604704626146884932062974315569542943190885154108778707078125 : Int) = (3068924814520002885061812862943900870815303571237076585738826901754903 : Int) * 227545787976449160208225 * 3986835593188382950676602900997334659852539098125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082E0LogY ^ 2) * q11EdgeS005G005082E0LogH3) = N3.frac (3068924814520002885061812862943900870815303571237076585738826901754903) (907187646584604704626146884932062974315569542943190885154108778707078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (907187646584604704626146884932062974315569542943190885154108778707078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (907187646584604704626146884932062974315569542943190885154108778707078125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 907187646584604704626146884932062974315569542943190885154108778707078125 + (3068924814520002885061812862943900870815303571237076585738826901754903 : Int) * 5) * (907187646584604704626146884932062974315569542943190885154108778707078125 : Int) = (184506454131440943810291189849356495733929212159875253616560582643170528 : Int) * 5 * 907187646584604704626146884932062974315569542943190885154108778707078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G005082E0LogY ^ 2) * q11EdgeS005G005082E0LogH3)) = N3.frac (184506454131440943810291189849356495733929212159875253616560582643170528) (907187646584604704626146884932062974315569542943190885154108778707078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (907187646584604704626146884932062974315569542943190885154108778707078125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (907187646584604704626146884932062974315569542943190885154108778707078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (184506454131440943810291189849356495733929212159875253616560582643170528 : Int) * 907187646584604704626146884932062974315569542943190885154108778707078125 = (184506454131440943810291189849356495733929212159875253616560582643170528 : Int) * 907187646584604704626146884932062974315569542943190885154108778707078125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G005082E0LogY ^ 2) * q11EdgeS005G005082E0LogH3)) = q11EdgeS005G005082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082E0LogY ^ 2) 2 3 q11EdgeS005G005082E0LogH3 q11EdgeS005G005082E0LogH2 q11EdgeS005G005082E0LogH3_exact hBridge32
theorem q11EdgeS005G005082E0LogH1_exact : hsum (q11EdgeS005G005082E0LogY ^ 2) 1 5 = q11EdgeS005G005082E0LogH1 := by
  have hBridge1 : q11EdgeS005G005082E0LogY = N3.frac (-72738216753) (477017597135) := by simp only [q11EdgeS005G005082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (477017597135 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (477017597135 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (227545787976449160208225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-72738216753 : Int) * (-72738216753 : Int) * (227545787976449160208225 : Int) = (5290848176406409863009 : Int) * 477017597135 * 477017597135 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogY) = N3.frac (5290848176406409863009) (227545787976449160208225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082E0LogY ^ 2) = (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogY) := pow_two q11EdgeS005G005082E0LogY
  have hBridge8 : (q11EdgeS005G005082E0LogY ^ 2) = N3.frac (5290848176406409863009) (227545787976449160208225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082E0LogH1 = N3.frac (209355314793723996930547112847484420391042104669498604618976179424942698697370547913148061174381) (619280183653783065770617242551379796420518124364270802626821301826728532005927989970719027734375) := by simp only [q11EdgeS005G005082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082E0LogH2 = N3.frac (184506454131440943810291189849356495733929212159875253616560582643170528) (907187646584604704626146884932062974315569542943190885154108778707078125) := by simp only [q11EdgeS005G005082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (227545787976449160208225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (907187646584604704626146884932062974315569542943190885154108778707078125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (206426727884594355256872414183793265473506041454756934208940433942242844001975996656906342578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5290848176406409863009 : Int) * (184506454131440943810291189849356495733929212159875253616560582643170528 : Int) * (206426727884594355256872414183793265473506041454756934208940433942242844001975996656906342578125 : Int) = (976195636376547224558232887897051639178687738247223470011915160899951565131517085413906198752 : Int) * 227545787976449160208225 * 907187646584604704626146884932062974315569542943190885154108778707078125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082E0LogY ^ 2) * q11EdgeS005G005082E0LogH2) = N3.frac (976195636376547224558232887897051639178687738247223470011915160899951565131517085413906198752) (206426727884594355256872414183793265473506041454756934208940433942242844001975996656906342578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (206426727884594355256872414183793265473506041454756934208940433942242844001975996656906342578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (619280183653783065770617242551379796420518124364270802626821301826728532005927989970719027734375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 206426727884594355256872414183793265473506041454756934208940433942242844001975996656906342578125 + (976195636376547224558232887897051639178687738247223470011915160899951565131517085413906198752 : Int) * 3) * (619280183653783065770617242551379796420518124364270802626821301826728532005927989970719027734375 : Int) = (209355314793723996930547112847484420391042104669498604618976179424942698697370547913148061174381 : Int) * 3 * 206426727884594355256872414183793265473506041454756934208940433942242844001975996656906342578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G005082E0LogY ^ 2) * q11EdgeS005G005082E0LogH2)) = N3.frac (209355314793723996930547112847484420391042104669498604618976179424942698697370547913148061174381) (619280183653783065770617242551379796420518124364270802626821301826728532005927989970719027734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (619280183653783065770617242551379796420518124364270802626821301826728532005927989970719027734375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (619280183653783065770617242551379796420518124364270802626821301826728532005927989970719027734375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (209355314793723996930547112847484420391042104669498604618976179424942698697370547913148061174381 : Int) * 619280183653783065770617242551379796420518124364270802626821301826728532005927989970719027734375 = (209355314793723996930547112847484420391042104669498604618976179424942698697370547913148061174381 : Int) * 619280183653783065770617242551379796420518124364270802626821301826728532005927989970719027734375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G005082E0LogY ^ 2) * q11EdgeS005G005082E0LogH2)) = q11EdgeS005G005082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082E0LogY ^ 2) 1 4 q11EdgeS005G005082E0LogH2 q11EdgeS005G005082E0LogH1 q11EdgeS005G005082E0LogH2_exact hBridge32
theorem q11EdgeS005G005082E0LogH0_exact : hsum (q11EdgeS005G005082E0LogY ^ 2) 0 6 = q11EdgeS005G005082E0LogH0 := by
  have hBridge1 : q11EdgeS005G005082E0LogY = N3.frac (-72738216753) (477017597135) := by simp only [q11EdgeS005G005082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (477017597135 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (477017597135 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (227545787976449160208225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-72738216753 : Int) * (-72738216753 : Int) * (227545787976449160208225 : Int) = (5290848176406409863009 : Int) * 477017597135 * 477017597135 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogY) = N3.frac (5290848176406409863009) (227545787976449160208225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082E0LogY ^ 2) = (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogY) := pow_two q11EdgeS005G005082E0LogY
  have hBridge8 : (q11EdgeS005G005082E0LogY ^ 2) = N3.frac (5290848176406409863009) (227545787976449160208225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082E0LogH0 = N3.frac (47340754851065860993530873932917740151246180958570021612608067792261681512152801682435030226344288391058670519620202268) (46971532455900072830126561189125513917768137980759620624923955371921074322142993113769139175341520422341713808330078125) := by simp only [q11EdgeS005G005082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082E0LogH1 = N3.frac (209355314793723996930547112847484420391042104669498604618976179424942698697370547913148061174381) (619280183653783065770617242551379796420518124364270802626821301826728532005927989970719027734375) := by simp only [q11EdgeS005G005082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (227545787976449160208225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (619280183653783065770617242551379796420518124364270802626821301826728532005927989970719027734375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (46971532455900072830126561189125513917768137980759620624923955371921074322142993113769139175341520422341713808330078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5290848176406409863009 : Int) * (209355314793723996930547112847484420391042104669498604618976179424942698697370547913148061174381 : Int) * (46971532455900072830126561189125513917768137980759620624923955371921074322142993113769139175341520422341713808330078125 : Int) = (369222395165788163404312743792226233478042977810400987684112420340607190009808568665891051002767968716956711290124143 : Int) * 227545787976449160208225 * 619280183653783065770617242551379796420518124364270802626821301826728532005927989970719027734375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082E0LogY ^ 2) * q11EdgeS005G005082E0LogH1) = N3.frac (369222395165788163404312743792226233478042977810400987684112420340607190009808568665891051002767968716956711290124143) (46971532455900072830126561189125513917768137980759620624923955371921074322142993113769139175341520422341713808330078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (46971532455900072830126561189125513917768137980759620624923955371921074322142993113769139175341520422341713808330078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (46971532455900072830126561189125513917768137980759620624923955371921074322142993113769139175341520422341713808330078125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 46971532455900072830126561189125513917768137980759620624923955371921074322142993113769139175341520422341713808330078125 + (369222395165788163404312743792226233478042977810400987684112420340607190009808568665891051002767968716956711290124143 : Int) * 1) * (46971532455900072830126561189125513917768137980759620624923955371921074322142993113769139175341520422341713808330078125 : Int) = (47340754851065860993530873932917740151246180958570021612608067792261681512152801682435030226344288391058670519620202268 : Int) * 1 * 46971532455900072830126561189125513917768137980759620624923955371921074322142993113769139175341520422341713808330078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G005082E0LogY ^ 2) * q11EdgeS005G005082E0LogH1)) = N3.frac (47340754851065860993530873932917740151246180958570021612608067792261681512152801682435030226344288391058670519620202268) (46971532455900072830126561189125513917768137980759620624923955371921074322142993113769139175341520422341713808330078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46971532455900072830126561189125513917768137980759620624923955371921074322142993113769139175341520422341713808330078125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (46971532455900072830126561189125513917768137980759620624923955371921074322142993113769139175341520422341713808330078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (47340754851065860993530873932917740151246180958570021612608067792261681512152801682435030226344288391058670519620202268 : Int) * 46971532455900072830126561189125513917768137980759620624923955371921074322142993113769139175341520422341713808330078125 = (47340754851065860993530873932917740151246180958570021612608067792261681512152801682435030226344288391058670519620202268 : Int) * 46971532455900072830126561189125513917768137980759620624923955371921074322142993113769139175341520422341713808330078125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G005082E0LogY ^ 2) * q11EdgeS005G005082E0LogH1)) = q11EdgeS005G005082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082E0LogY ^ 2) 0 5 q11EdgeS005G005082E0LogH1 q11EdgeS005G005082E0LogH0 q11EdgeS005G005082E0LogH1_exact hBridge32
theorem q11EdgeS005G005082E0LogP0_exact : (q11EdgeS005G005082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G005082E0LogP0 := by
  have hBridge1 : q11EdgeS005G005082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G005082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G005082E0LogP1_exact : (q11EdgeS005G005082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G005082E0LogP1 := by
  have hBridge1 : q11EdgeS005G005082E0LogP1 = N3.frac (5290848176406409863009) (227545787976449160208225) := by simp only [q11EdgeS005G005082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082E0LogY = N3.frac (-72738216753) (477017597135) := by simp only [q11EdgeS005G005082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (477017597135 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (477017597135 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (227545787976449160208225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-72738216753 : Int) * (-72738216753 : Int) * (227545787976449160208225 : Int) = (5290848176406409863009 : Int) * 477017597135 * 477017597135 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogY) = N3.frac (5290848176406409863009) (227545787976449160208225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082E0LogY ^ 2) = (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogY) := pow_two q11EdgeS005G005082E0LogY
  have hBridge10 : (q11EdgeS005G005082E0LogY ^ 2) = N3.frac (5290848176406409863009) (227545787976449160208225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (227545787976449160208225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (227545787976449160208225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (5290848176406409863009 : Int) * (227545787976449160208225 : Int) = (5290848176406409863009 : Int) * 1 * 227545787976449160208225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082E0LogP0 * (q11EdgeS005G005082E0LogY ^ 2)) = N3.frac (5290848176406409863009) (227545787976449160208225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (227545787976449160208225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (227545787976449160208225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5290848176406409863009 : Int) * 227545787976449160208225 = (5290848176406409863009 : Int) * 227545787976449160208225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082E0LogP0 * (q11EdgeS005G005082E0LogY ^ 2)) = q11EdgeS005G005082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082E0LogY ^ 2) 0 q11EdgeS005G005082E0LogP0 q11EdgeS005G005082E0LogP1 q11EdgeS005G005082E0LogP0_exact hBridge19
theorem q11EdgeS005G005082E0LogP2_exact : (q11EdgeS005G005082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G005082E0LogP2 := by
  have hBridge1 : q11EdgeS005G005082E0LogP2 = N3.frac (27993074425783032740984324019918994146534081) (51777085625823155203592245467497852725357650625) := by simp only [q11EdgeS005G005082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082E0LogP1 = N3.frac (5290848176406409863009) (227545787976449160208225) := by simp only [q11EdgeS005G005082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082E0LogY = N3.frac (-72738216753) (477017597135) := by simp only [q11EdgeS005G005082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (477017597135 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (477017597135 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (227545787976449160208225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-72738216753 : Int) * (-72738216753 : Int) * (227545787976449160208225 : Int) = (5290848176406409863009 : Int) * 477017597135 * 477017597135 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogY) = N3.frac (5290848176406409863009) (227545787976449160208225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082E0LogY ^ 2) = (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogY) := pow_two q11EdgeS005G005082E0LogY
  have hBridge10 : (q11EdgeS005G005082E0LogY ^ 2) = N3.frac (5290848176406409863009) (227545787976449160208225) := hBridge9.trans hBridge8
  have hInt11 : (227545787976449160208225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (227545787976449160208225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (51777085625823155203592245467497852725357650625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5290848176406409863009 : Int) * (5290848176406409863009 : Int) * (51777085625823155203592245467497852725357650625 : Int) = (27993074425783032740984324019918994146534081 : Int) * 227545787976449160208225 * 227545787976449160208225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082E0LogP1 * (q11EdgeS005G005082E0LogY ^ 2)) = N3.frac (27993074425783032740984324019918994146534081) (51777085625823155203592245467497852725357650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51777085625823155203592245467497852725357650625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (51777085625823155203592245467497852725357650625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27993074425783032740984324019918994146534081 : Int) * 51777085625823155203592245467497852725357650625 = (27993074425783032740984324019918994146534081 : Int) * 51777085625823155203592245467497852725357650625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082E0LogP1 * (q11EdgeS005G005082E0LogY ^ 2)) = q11EdgeS005G005082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082E0LogY ^ 2) 1 q11EdgeS005G005082E0LogP1 q11EdgeS005G005082E0LogP2 q11EdgeS005G005082E0LogP1_exact hBridge19
theorem q11EdgeS005G005082E0LogP3_exact : (q11EdgeS005G005082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G005082E0LogP3 := by
  have hBridge1 : q11EdgeS005G005082E0LogP3 = N3.frac (148107106777663067691968414859201398752696265779056244731359709729) (11781657747852009150988920583533285380721682375885595911092321801390625) := by simp only [q11EdgeS005G005082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082E0LogP2 = N3.frac (27993074425783032740984324019918994146534081) (51777085625823155203592245467497852725357650625) := by simp only [q11EdgeS005G005082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082E0LogY = N3.frac (-72738216753) (477017597135) := by simp only [q11EdgeS005G005082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (477017597135 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (477017597135 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (227545787976449160208225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-72738216753 : Int) * (-72738216753 : Int) * (227545787976449160208225 : Int) = (5290848176406409863009 : Int) * 477017597135 * 477017597135 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogY) = N3.frac (5290848176406409863009) (227545787976449160208225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082E0LogY ^ 2) = (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogY) := pow_two q11EdgeS005G005082E0LogY
  have hBridge10 : (q11EdgeS005G005082E0LogY ^ 2) = N3.frac (5290848176406409863009) (227545787976449160208225) := hBridge9.trans hBridge8
  have hInt11 : (51777085625823155203592245467497852725357650625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (227545787976449160208225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11781657747852009150988920583533285380721682375885595911092321801390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27993074425783032740984324019918994146534081 : Int) * (5290848176406409863009 : Int) * (11781657747852009150988920583533285380721682375885595911092321801390625 : Int) = (148107106777663067691968414859201398752696265779056244731359709729 : Int) * 51777085625823155203592245467497852725357650625 * 227545787976449160208225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082E0LogP2 * (q11EdgeS005G005082E0LogY ^ 2)) = N3.frac (148107106777663067691968414859201398752696265779056244731359709729) (11781657747852009150988920583533285380721682375885595911092321801390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11781657747852009150988920583533285380721682375885595911092321801390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11781657747852009150988920583533285380721682375885595911092321801390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (148107106777663067691968414859201398752696265779056244731359709729 : Int) * 11781657747852009150988920583533285380721682375885595911092321801390625 = (148107106777663067691968414859201398752696265779056244731359709729 : Int) * 11781657747852009150988920583533285380721682375885595911092321801390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082E0LogP2 * (q11EdgeS005G005082E0LogY ^ 2)) = q11EdgeS005G005082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082E0LogY ^ 2) 2 q11EdgeS005G005082E0LogP2 q11EdgeS005G005082E0LogP3 q11EdgeS005G005082E0LogP2_exact hBridge19
theorem q11EdgeS005G005082E0LogP4_exact : (q11EdgeS005G005082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G005082E0LogP4 := by
  have hBridge1 : q11EdgeS005G005082E0LogP4 = N3.frac (783612215807428068216785000369268594699834633369355424282976233302146981941264894514561) (2680866595903822795543797586802509941214364174737103041674551090158997974051636320219562890625) := by simp only [q11EdgeS005G005082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082E0LogP3 = N3.frac (148107106777663067691968414859201398752696265779056244731359709729) (11781657747852009150988920583533285380721682375885595911092321801390625) := by simp only [q11EdgeS005G005082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082E0LogY = N3.frac (-72738216753) (477017597135) := by simp only [q11EdgeS005G005082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (477017597135 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (477017597135 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (227545787976449160208225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-72738216753 : Int) * (-72738216753 : Int) * (227545787976449160208225 : Int) = (5290848176406409863009 : Int) * 477017597135 * 477017597135 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogY) = N3.frac (5290848176406409863009) (227545787976449160208225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082E0LogY ^ 2) = (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogY) := pow_two q11EdgeS005G005082E0LogY
  have hBridge10 : (q11EdgeS005G005082E0LogY ^ 2) = N3.frac (5290848176406409863009) (227545787976449160208225) := hBridge9.trans hBridge8
  have hInt11 : (11781657747852009150988920583533285380721682375885595911092321801390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (227545787976449160208225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2680866595903822795543797586802509941214364174737103041674551090158997974051636320219562890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (148107106777663067691968414859201398752696265779056244731359709729 : Int) * (5290848176406409863009 : Int) * (2680866595903822795543797586802509941214364174737103041674551090158997974051636320219562890625 : Int) = (783612215807428068216785000369268594699834633369355424282976233302146981941264894514561 : Int) * 11781657747852009150988920583533285380721682375885595911092321801390625 * 227545787976449160208225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082E0LogP3 * (q11EdgeS005G005082E0LogY ^ 2)) = N3.frac (783612215807428068216785000369268594699834633369355424282976233302146981941264894514561) (2680866595903822795543797586802509941214364174737103041674551090158997974051636320219562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2680866595903822795543797586802509941214364174737103041674551090158997974051636320219562890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2680866595903822795543797586802509941214364174737103041674551090158997974051636320219562890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (783612215807428068216785000369268594699834633369355424282976233302146981941264894514561 : Int) * 2680866595903822795543797586802509941214364174737103041674551090158997974051636320219562890625 = (783612215807428068216785000369268594699834633369355424282976233302146981941264894514561 : Int) * 2680866595903822795543797586802509941214364174737103041674551090158997974051636320219562890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082E0LogP3 * (q11EdgeS005G005082E0LogY ^ 2)) = q11EdgeS005G005082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082E0LogY ^ 2) 3 q11EdgeS005G005082E0LogP3 q11EdgeS005G005082E0LogP4 q11EdgeS005G005082E0LogP3_exact hBridge19
theorem q11EdgeS005G005082E0LogP5_exact : (q11EdgeS005G005082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G005082E0LogP5 := by
  have hBridge1 : q11EdgeS005G005082E0LogP5 = N3.frac (4145973263014516895254456277316509169636183801449368617685884389899490259314974684911529734954579571565774049) (610019902024676270521124171287344336594391402347527540583427991843130835352506404074923885394045719770671607900390625) := by simp only [q11EdgeS005G005082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082E0LogP4 = N3.frac (783612215807428068216785000369268594699834633369355424282976233302146981941264894514561) (2680866595903822795543797586802509941214364174737103041674551090158997974051636320219562890625) := by simp only [q11EdgeS005G005082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082E0LogY = N3.frac (-72738216753) (477017597135) := by simp only [q11EdgeS005G005082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (477017597135 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (477017597135 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (227545787976449160208225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-72738216753 : Int) * (-72738216753 : Int) * (227545787976449160208225 : Int) = (5290848176406409863009 : Int) * 477017597135 * 477017597135 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogY) = N3.frac (5290848176406409863009) (227545787976449160208225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082E0LogY ^ 2) = (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogY) := pow_two q11EdgeS005G005082E0LogY
  have hBridge10 : (q11EdgeS005G005082E0LogY ^ 2) = N3.frac (5290848176406409863009) (227545787976449160208225) := hBridge9.trans hBridge8
  have hInt11 : (2680866595903822795543797586802509941214364174737103041674551090158997974051636320219562890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (227545787976449160208225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (610019902024676270521124171287344336594391402347527540583427991843130835352506404074923885394045719770671607900390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (783612215807428068216785000369268594699834633369355424282976233302146981941264894514561 : Int) * (5290848176406409863009 : Int) * (610019902024676270521124171287344336594391402347527540583427991843130835352506404074923885394045719770671607900390625 : Int) = (4145973263014516895254456277316509169636183801449368617685884389899490259314974684911529734954579571565774049 : Int) * 2680866595903822795543797586802509941214364174737103041674551090158997974051636320219562890625 * 227545787976449160208225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082E0LogP4 * (q11EdgeS005G005082E0LogY ^ 2)) = N3.frac (4145973263014516895254456277316509169636183801449368617685884389899490259314974684911529734954579571565774049) (610019902024676270521124171287344336594391402347527540583427991843130835352506404074923885394045719770671607900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (610019902024676270521124171287344336594391402347527540583427991843130835352506404074923885394045719770671607900390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (610019902024676270521124171287344336594391402347527540583427991843130835352506404074923885394045719770671607900390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4145973263014516895254456277316509169636183801449368617685884389899490259314974684911529734954579571565774049 : Int) * 610019902024676270521124171287344336594391402347527540583427991843130835352506404074923885394045719770671607900390625 = (4145973263014516895254456277316509169636183801449368617685884389899490259314974684911529734954579571565774049 : Int) * 610019902024676270521124171287344336594391402347527540583427991843130835352506404074923885394045719770671607900390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082E0LogP4 * (q11EdgeS005G005082E0LogY ^ 2)) = q11EdgeS005G005082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082E0LogY ^ 2) 4 q11EdgeS005G005082E0LogP4 q11EdgeS005G005082E0LogP5 q11EdgeS005G005082E0LogP4_exact hBridge19
theorem q11EdgeS005G005082E0LogP6_exact : (q11EdgeS005G005082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G005082E0LogP6 := by
  have hBridge1 : q11EdgeS005G005082E0LogP6 = N3.frac (21935715078050089402638929588490482292717860255265071908351585520809854831318464200717470567431398507933157853697020766887137253441) (138807459287521276438252937401674245948848268097859821747063006395142881167949741689357662811941589364652168646092656542480760008183837890625) := by simp only [q11EdgeS005G005082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082E0LogP5 = N3.frac (4145973263014516895254456277316509169636183801449368617685884389899490259314974684911529734954579571565774049) (610019902024676270521124171287344336594391402347527540583427991843130835352506404074923885394045719770671607900390625) := by simp only [q11EdgeS005G005082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082E0LogY = N3.frac (-72738216753) (477017597135) := by simp only [q11EdgeS005G005082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (477017597135 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (477017597135 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (227545787976449160208225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-72738216753 : Int) * (-72738216753 : Int) * (227545787976449160208225 : Int) = (5290848176406409863009 : Int) * 477017597135 * 477017597135 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogY) = N3.frac (5290848176406409863009) (227545787976449160208225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082E0LogY ^ 2) = (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogY) := pow_two q11EdgeS005G005082E0LogY
  have hBridge10 : (q11EdgeS005G005082E0LogY ^ 2) = N3.frac (5290848176406409863009) (227545787976449160208225) := hBridge9.trans hBridge8
  have hInt11 : (610019902024676270521124171287344336594391402347527540583427991843130835352506404074923885394045719770671607900390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (227545787976449160208225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (138807459287521276438252937401674245948848268097859821747063006395142881167949741689357662811941589364652168646092656542480760008183837890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4145973263014516895254456277316509169636183801449368617685884389899490259314974684911529734954579571565774049 : Int) * (5290848176406409863009 : Int) * (138807459287521276438252937401674245948848268097859821747063006395142881167949741689357662811941589364652168646092656542480760008183837890625 : Int) = (21935715078050089402638929588490482292717860255265071908351585520809854831318464200717470567431398507933157853697020766887137253441 : Int) * 610019902024676270521124171287344336594391402347527540583427991843130835352506404074923885394045719770671607900390625 * 227545787976449160208225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082E0LogP5 * (q11EdgeS005G005082E0LogY ^ 2)) = N3.frac (21935715078050089402638929588490482292717860255265071908351585520809854831318464200717470567431398507933157853697020766887137253441) (138807459287521276438252937401674245948848268097859821747063006395142881167949741689357662811941589364652168646092656542480760008183837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (138807459287521276438252937401674245948848268097859821747063006395142881167949741689357662811941589364652168646092656542480760008183837890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (138807459287521276438252937401674245948848268097859821747063006395142881167949741689357662811941589364652168646092656542480760008183837890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21935715078050089402638929588490482292717860255265071908351585520809854831318464200717470567431398507933157853697020766887137253441 : Int) * 138807459287521276438252937401674245948848268097859821747063006395142881167949741689357662811941589364652168646092656542480760008183837890625 = (21935715078050089402638929588490482292717860255265071908351585520809854831318464200717470567431398507933157853697020766887137253441 : Int) * 138807459287521276438252937401674245948848268097859821747063006395142881167949741689357662811941589364652168646092656542480760008183837890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082E0LogP5 * (q11EdgeS005G005082E0LogY ^ 2)) = q11EdgeS005G005082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082E0LogY ^ 2) 5 q11EdgeS005G005082E0LogP5 q11EdgeS005G005082E0LogP6 q11EdgeS005G005082E0LogP5_exact hBridge19
def q11EdgeS005G005082E0LogPositive : QI := ⟨((1186292046165 : Rat) / 1099511627776), ((1186292046275 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G005082E0LogPositive_exact : logPos q11EdgeS005G005082E0LogArgument q11EdgeS005G005082E0LogK = q11EdgeS005G005082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G005082E0LogArgument q11EdgeS005G005082E0LogK q11EdgeS005G005082E0LogDown q11EdgeS005G005082E0LogUp q11EdgeS005G005082E0LogY q11EdgeS005G005082E0LogH0 q11EdgeS005G005082E0LogP6 q11EdgeS005G005082E0LogPositive
    q11EdgeS005G005082E0LogDown_exact q11EdgeS005G005082E0LogUp_exact q11EdgeS005G005082E0LogY_exact q11EdgeS005G005082E0LogH0_exact q11EdgeS005G005082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082E0LogDown = N3.frac (202139690191) (274877906944) := by simp only [q11EdgeS005G005082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082E0LogUp = N3.frac (808558760765) (1099511627776) := by simp only [q11EdgeS005G005082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G005082E0LogY = N3.frac (-72738216753) (477017597135) := by simp only [q11EdgeS005G005082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G005082E0LogH0 = N3.frac (47340754851065860993530873932917740151246180958570021612608067792261681512152801682435030226344288391058670519620202268) (46971532455900072830126561189125513917768137980759620624923955371921074322142993113769139175341520422341713808330078125) := by simp only [q11EdgeS005G005082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G005082E0LogP6 = N3.frac (21935715078050089402638929588490482292717860255265071908351585520809854831318464200717470567431398507933157853697020766887137253441) (138807459287521276438252937401674245948848268097859821747063006395142881167949741689357662811941589364652168646092656542480760008183837890625) := by simp only [q11EdgeS005G005082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (202139690191 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G005082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (477017597135 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-72738216753 : Int) * 1 < (0 : Int) * 477017597135 := by decide +kernel
  have hBridge16 : q11EdgeS005G005082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G005082E0LogY) = N3.frac (72738216753) (477017597135) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-72738216753) (477017597135))
  have hInt18 : (477017597135 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (46971532455900072830126561189125513917768137980759620624923955371921074322142993113769139175341520422341713808330078125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22406247545862118095098471256377200940975757161645085092535412283613766122016399499007006452538807514862974690727463814134326171875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-72738216753 : Int) * (47340754851065860993530873932917740151246180958570021612608067792261681512152801682435030226344288391058670519620202268 : Int) * (22406247545862118095098471256377200940975757161645085092535412283613766122016399499007006452538807514862974690727463814134326171875 : Int) = (-3443482087607464830026016638930088164840275713627927544985780232710048365927223292433182301443937499792367203396145411807486195804 : Int) * 477017597135 * 46971532455900072830126561189125513917768137980759620624923955371921074322142993113769139175341520422341713808330078125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogH0) = N3.frac (-3443482087607464830026016638930088164840275713627927544985780232710048365927223292433182301443937499792367203396145411807486195804) (22406247545862118095098471256377200940975757161645085092535412283613766122016399499007006452538807514862974690727463814134326171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (22406247545862118095098471256377200940975757161645085092535412283613766122016399499007006452538807514862974690727463814134326171875 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (22406247545862118095098471256377200940975757161645085092535412283613766122016399499007006452538807514862974690727463814134326171875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-3443482087607464830026016638930088164840275713627927544985780232710048365927223292433182301443937499792367203396145411807486195804 : Int) * (22406247545862118095098471256377200940975757161645085092535412283613766122016399499007006452538807514862974690727463814134326171875 : Int) = (-6886964175214929660052033277860176329680551427255855089971560465420096731854446584866364602887874999584734406792290823614972391608 : Int) * 1 * 22406247545862118095098471256377200940975757161645085092535412283613766122016399499007006452538807514862974690727463814134326171875 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogH0)) = N3.frac (-6886964175214929660052033277860176329680551427255855089971560465420096731854446584866364602887874999584734406792290823614972391608) (22406247545862118095098471256377200940975757161645085092535412283613766122016399499007006452538807514862974690727463814134326171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (477017597135 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (138807459287521276438252937401674245948848268097859821747063006395142881167949741689357662811941589364652168646092656542480760008183837890625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (66213600693747738376763507396702219128532608968747369205843413054060195509736228155101327916151924342699248792625905230463009191072457285928304443359375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (72738216753 : Int) * (21935715078050089402638929588490482292717860255265071908351585520809854831318464200717470567431398507933157853697020766887137253441 : Int) * (66213600693747738376763507396702219128532608968747369205843413054060195509736228155101327916151924342699248792625905230463009191072457285928304443359375 : Int) = (1595564797979257715560178750603525795085220112721834709939808978543883612818906701802858272247722967127962825997978158932178874628452553097073 : Int) * 477017597135 * 138807459287521276438252937401674245948848268097859821747063006395142881167949741689357662811941589364652168646092656542480760008183837890625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G005082E0LogY) * q11EdgeS005G005082E0LogP6) = N3.frac (1595564797979257715560178750603525795085220112721834709939808978543883612818906701802858272247722967127962825997978158932178874628452553097073) (66213600693747738376763507396702219128532608968747369205843413054060195509736228155101327916151924342699248792625905230463009191072457285928304443359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (477017597135 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (477017597135 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (227545787976449160208225 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-72738216753 : Int) * (-72738216753 : Int) * (227545787976449160208225 : Int) = (5290848176406409863009 : Int) * 477017597135 * 477017597135 := by decide +kernel
  have hBridge37 : (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogY) = N3.frac (5290848176406409863009) (227545787976449160208225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G005082E0LogY ^ 2) = (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogY) := pow_two q11EdgeS005G005082E0LogY
  have hBridge39 : (q11EdgeS005G005082E0LogY ^ 2) = N3.frac (5290848176406409863009) (227545787976449160208225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (227545787976449160208225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (227545787976449160208225 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 227545787976449160208225 - (5290848176406409863009 : Int) * 1) * (227545787976449160208225 : Int) = (222254939800042750345216 : Int) * 1 * 227545787976449160208225 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G005082E0LogY ^ 2)) = N3.frac (222254939800042750345216) (227545787976449160208225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (66213600693747738376763507396702219128532608968747369205843413054060195509736228155101327916151924342699248792625905230463009191072457285928304443359375 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (227545787976449160208225 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (64674015577278450274599768344143475080425899218215399608647828547596541559478749359302317734335326498113075567239655265403484705920376215961600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (222254939800042750345216 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1595564797979257715560178750603525795085220112721834709939808978543883612818906701802858272247722967127962825997978158932178874628452553097073 : Int) * 227545787976449160208225 * (64674015577278450274599768344143475080425899218215399608647828547596541559478749359302317734335326498113075567239655265403484705920376215961600000000000 : Int) = (1595564797979257715560178750603525795085220112721834709939808978543883612818906701802858272247722967127962825997978158932178874628452553097073 : Int) * 66213600693747738376763507396702219128532608968747369205843413054060195509736228155101327916151924342699248792625905230463009191072457285928304443359375 * (222254939800042750345216 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G005082E0LogY) * q11EdgeS005G005082E0LogP6) / ((1 : Rat) - (q11EdgeS005G005082E0LogY ^ 2))) = N3.frac (1595564797979257715560178750603525795085220112721834709939808978543883612818906701802858272247722967127962825997978158932178874628452553097073) (64674015577278450274599768344143475080425899218215399608647828547596541559478749359302317734335326498113075567239655265403484705920376215961600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (64674015577278450274599768344143475080425899218215399608647828547596541559478749359302317734335326498113075567239655265403484705920376215961600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (32337007788639225137299884172071737540212949609107699804323914273798270779739374679651158867167663249056537783619827632701742352960188107980800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1595564797979257715560178750603525795085220112721834709939808978543883612818906701802858272247722967127962825997978158932178874628452553097073 : Int) * (32337007788639225137299884172071737540212949609107699804323914273798270779739374679651158867167663249056537783619827632701742352960188107980800000000000 : Int) = (1595564797979257715560178750603525795085220112721834709939808978543883612818906701802858272247722967127962825997978158932178874628452553097073 : Int) * 1 * 64674015577278450274599768344143475080425899218215399608647828547596541559478749359302317734335326498113075567239655265403484705920376215961600000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G005082E0LogY) * q11EdgeS005G005082E0LogP6) / ((1 : Rat) - (q11EdgeS005G005082E0LogY ^ 2)))) = N3.frac (1595564797979257715560178750603525795085220112721834709939808978543883612818906701802858272247722967127962825997978158932178874628452553097073) (32337007788639225137299884172071737540212949609107699804323914273798270779739374679651158867167663249056537783619827632701742352960188107980800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G005082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G005082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G005082E0LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G005082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((808558760765 : Int) * 274877906944 - (202139690191 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge71 : (q11EdgeS005G005082E0LogUp - q11EdgeS005G005082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (808558760764 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (202139690191 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 274877906944 * (808558760764 : Int) = (1 : Int) * 1099511627776 * (202139690191 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G005082E0LogUp - q11EdgeS005G005082E0LogDown) / q11EdgeS005G005082E0LogDown) = N3.frac (1) (808558760764) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (22406247545862118095098471256377200940975757161645085092535412283613766122016399499007006452538807514862974690727463814134326171875 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (32337007788639225137299884172071737540212949609107699804323914273798270779739374679651158867167663249056537783619827632701742352960188107980800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (497989919945044067114418216249904758119279423980258576986588279816493370007986370066627846554382014035470681867745345543606832235586896862904320000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-6886964175214929660052033277860176329680551427255855089971560465420096731854446584866364602887874999584734406792290823614972391608 : Int) * 32337007788639225137299884172071737540212949609107699804323914273798270779739374679651158867167663249056537783619827632701742352960188107980800000000000 - (1595564797979257715560178750603525795085220112721834709939808978543883612818906701802858272247722967127962825997978158932178874628452553097073 : Int) * 22406247545862118095098471256377200940975757161645085092535412283613766122016399499007006452538807514862974690727463814134326171875) * (497989919945044067114418216249904758119279423980258576986588279816493370007986370066627846554382014035470681867745345543606832235586896862904320000000000 : Int) = (-153066180841316224264088547218864207251063012572655052497883172960138771849376377122165197891270340743677988692508848656286078715897062092598924431829657 : Int) * 22406247545862118095098471256377200940975757161645085092535412283613766122016399499007006452538807514862974690727463814134326171875 * 32337007788639225137299884172071737540212949609107699804323914273798270779739374679651158867167663249056537783619827632701742352960188107980800000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082E0LogY) * q11EdgeS005G005082E0LogP6) / ((1 : Rat) - (q11EdgeS005G005082E0LogY ^ 2))))) = N3.frac (-153066180841316224264088547218864207251063012572655052497883172960138771849376377122165197891270340743677988692508848656286078715897062092598924431829657) (497989919945044067114418216249904758119279423980258576986588279816493370007986370066627846554382014035470681867745345543606832235586896862904320000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G005082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (497989919945044067114418216249904758119279423980258576986588279816493370007986370066627846554382014035470681867745345543606832235586896862904320000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (24315914059816604839571201965327380767542940624036063329423255850414715332421209475909562820038184279075716888073503200371427355253266448384000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-153066180841316224264088547218864207251063012572655052497883172960138771849376377122165197891270340743677988692508848656286078715897062092598924431829657 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 497989919945044067114418216249904758119279423980258576986588279816493370007986370066627846554382014035470681867745345543606832235586896862904320000000000) * (24315914059816604839571201965327380767542940624036063329423255850414715332421209475909562820038184279075716888073503200371427355253266448384000000000000000000000 : Int) = (26235079935207232204513692394619392302092115943309916222053944930293671951765263415828896557723050365649390911070474869648461173579895693508244980897714608561131 : Int) * 497989919945044067114418216249904758119279423980258576986588279816493370007986370066627846554382014035470681867745345543606832235586896862904320000000000 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082E0LogY) * q11EdgeS005G005082E0LogP6) / ((1 : Rat) - (q11EdgeS005G005082E0LogY ^ 2))))) + ((q11EdgeS005G005082E0LogK : Rat) * L2.lo)) = N3.frac (26235079935207232204513692394619392302092115943309916222053944930293671951765263415828896557723050365649390911070474869648461173579895693508244980897714608561131) (24315914059816604839571201965327380767542940624036063329423255850414715332421209475909562820038184279075716888073503200371427355253266448384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (22406247545862118095098471256377200940975757161645085092535412283613766122016399499007006452538807514862974690727463814134326171875 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (32337007788639225137299884172071737540212949609107699804323914273798270779739374679651158867167663249056537783619827632701742352960188107980800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (2489949599725220335572091081249523790596397119901292884932941399082466850039931850333139232771910070177353409338726727718034161177934484314521600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-6886964175214929660052033277860176329680551427255855089971560465420096731854446584866364602887874999584734406792290823614972391608 : Int) * 32337007788639225137299884172071737540212949609107699804323914273798270779739374679651158867167663249056537783619827632701742352960188107980800000000000 + (1595564797979257715560178750603525795085220112721834709939808978543883612818906701802858272247722967127962825997978158932178874628452553097073 : Int) * 22406247545862118095098471256377200940975757161645085092535412283613766122016399499007006452538807514862974690727463814134326171875) * (2489949599725220335572091081249523790596397119901292884932941399082466850039931850333139232771910070177353409338726727718034161177934484314521600000000000 : Int) = (-765330903960864142431637047898053508662372090420151365130253319469963276551123809236714357378711529792240606524837968077741757103929763770212928982199043 : Int) * 22406247545862118095098471256377200940975757161645085092535412283613766122016399499007006452538807514862974690727463814134326171875 * 32337007788639225137299884172071737540212949609107699804323914273798270779739374679651158867167663249056537783619827632701742352960188107980800000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082E0LogY) * q11EdgeS005G005082E0LogP6) / ((1 : Rat) - (q11EdgeS005G005082E0LogY ^ 2))))) = N3.frac (-765330903960864142431637047898053508662372090420151365130253319469963276551123809236714357378711529792240606524837968077741757103929763770212928982199043) (2489949599725220335572091081249523790596397119901292884932941399082466850039931850333139232771910070177353409338726727718034161177934484314521600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2489949599725220335572091081249523790596397119901292884932941399082466850039931850333139232771910070177353409338726727718034161177934484314521600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (808558760764 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (2489949599725220335572091081249523790596397119901292884932941399082466850039931850333139232771910070177353409338726727718034161177934484314521600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-765330903960864142431637047898053508662372090420151365130253319469963276551123809236714357378711529792240606524837968077741757103929763770212928982199043 : Int) * 808558760764 + (1 : Int) * 2489949599725220335572091081249523790596397119901292884932941399082466850039931850333139232771910070177353409338726727718034161177934484314521600000000000) * (2489949599725220335572091081249523790596397119901292884932941399082466850039931850333139232771910070177353409338726727718034161177934484314521600000000000 : Int) = (-765330903957784651217699190063053900600108534916743003423434009836952821207763879566651855573146541722208121582528351750767351614946392459518528982199043 : Int) * 2489949599725220335572091081249523790596397119901292884932941399082466850039931850333139232771910070177353409338726727718034161177934484314521600000000000 * 808558760764 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082E0LogY) * q11EdgeS005G005082E0LogP6) / ((1 : Rat) - (q11EdgeS005G005082E0LogY ^ 2))))) + ((q11EdgeS005G005082E0LogUp - q11EdgeS005G005082E0LogDown) / q11EdgeS005G005082E0LogDown)) = N3.frac (-765330903957784651217699190063053900600108534916743003423434009836952821207763879566651855573146541722208121582528351750767351614946392459518528982199043) (2489949599725220335572091081249523790596397119901292884932941399082466850039931850333139232771910070177353409338726727718034161177934484314521600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G005082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2489949599725220335572091081249523790596397119901292884932941399082466850039931850333139232771910070177353409338726727718034161177934484314521600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (24315914059816604839571201965327380767542940624036063329423255850414715332421209475909562820038184279075716888073503200371427355253266448384000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-765330903957784651217699190063053900600108534916743003423434009836952821207763879566651855573146541722208121582528351750767351614946392459518528982199043 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2489949599725220335572091081249523790596397119901292884932941399082466850039931850333139232771910070177353409338726727718034161177934484314521600000000000) * (24315914059816604839571201965327380767542940624036063329423255850414715332421209475909562820038184279075716888073503200371427355253266448384000000000000000000000 : Int) = (26235079937636885232909429164450618633404134596718425076030259863922027653024871705304864014591068194720173141007581428935743876540993071036684058039366082864149 : Int) * 2489949599725220335572091081249523790596397119901292884932941399082466850039931850333139232771910070177353409338726727718034161177934484314521600000000000 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082E0LogY) * q11EdgeS005G005082E0LogP6) / ((1 : Rat) - (q11EdgeS005G005082E0LogY ^ 2))))) + ((q11EdgeS005G005082E0LogUp - q11EdgeS005G005082E0LogDown) / q11EdgeS005G005082E0LogDown)) + ((q11EdgeS005G005082E0LogK : Rat) * L2.hi)) = N3.frac (26235079937636885232909429164450618633404134596718425076030259863922027653024871705304864014591068194720173141007581428935743876540993071036684058039366082864149) (24315914059816604839571201965327380767542940624036063329423255850414715332421209475909562820038184279075716888073503200371427355253266448384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (24315914059816604839571201965327380767542940624036063329423255850414715332421209475909562820038184279075716888073503200371427355253266448384000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1186292046165 : Int) * 24315914059816604839571201965327380767542940624036063329423255850414715332421209475909562820038184279075716888073503200371427355253266448384000000000000000000000 ≤ (26235079935207232204513692394619392302092115943309916222053944930293671951765263415828896557723050365649390911070474869648461173579895693508244980897714608561131 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (26235079935207232204513692394619392302092115943309916222053944930293671951765263415828896557723050365649390911070474869648461173579895693508244980897714608561131 : Int) * 1099511627776 < ((1186292046165 : Int)+1) * 24315914059816604839571201965327380767542940624036063329423255850414715332421209475909562820038184279075716888073503200371427355253266448384000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082E0LogY) * q11EdgeS005G005082E0LogP6) / ((1 : Rat) - (q11EdgeS005G005082E0LogY ^ 2))))) + ((q11EdgeS005G005082E0LogK : Rat) * L2.lo))) = N3.frac (1186292046165) 1099511627776 := root129_rdn_cert (1186292046165 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (24315914059816604839571201965327380767542940624036063329423255850414715332421209475909562820038184279075716888073503200371427355253266448384000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1186292046275 : Int)-1) * 24315914059816604839571201965327380767542940624036063329423255850414715332421209475909562820038184279075716888073503200371427355253266448384000000000000000000000 < (26235079937636885232909429164450618633404134596718425076030259863922027653024871705304864014591068194720173141007581428935743876540993071036684058039366082864149 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (26235079937636885232909429164450618633404134596718425076030259863922027653024871705304864014591068194720173141007581428935743876540993071036684058039366082864149 : Int) * 1099511627776 ≤ (1186292046275 : Int) * 24315914059816604839571201965327380767542940624036063329423255850414715332421209475909562820038184279075716888073503200371427355253266448384000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082E0LogY) * q11EdgeS005G005082E0LogP6) / ((1 : Rat) - (q11EdgeS005G005082E0LogY ^ 2))))) + ((q11EdgeS005G005082E0LogUp - q11EdgeS005G005082E0LogDown) / q11EdgeS005G005082E0LogDown)) + ((q11EdgeS005G005082E0LogK : Rat) * L2.hi))) = N3.frac (1186292046275) 1099511627776 := root129_rup_cert (1186292046275 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G005082E0LogPositive.lo = N3.frac (1186292046165) (1099511627776) := by simp only [q11EdgeS005G005082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G005082E0LogPositive.hi = N3.frac (1186292046275) (1099511627776) := by simp only [q11EdgeS005G005082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1186292046165 : Int) * 1099511627776 = (1186292046165 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082E0LogY) * q11EdgeS005G005082E0LogP6) / ((1 : Rat) - (q11EdgeS005G005082E0LogY ^ 2))))) + ((q11EdgeS005G005082E0LogK : Rat) * L2.lo))) = q11EdgeS005G005082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1186292046275 : Int) * 1099511627776 = (1186292046275 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G005082E0LogY * q11EdgeS005G005082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082E0LogY) * q11EdgeS005G005082E0LogP6) / ((1 : Rat) - (q11EdgeS005G005082E0LogY ^ 2))))) + ((q11EdgeS005G005082E0LogUp - q11EdgeS005G005082E0LogDown) / q11EdgeS005G005082E0LogDown)) + ((q11EdgeS005G005082E0LogK : Rat) * L2.hi))) = q11EdgeS005G005082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G005082E0LogValue : QI := ⟨((1186292046165 : Rat) / 1099511627776), ((1186292046275 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G005082E0LogValue_exact : logI q11EdgeS005G005082E0LogArgument = q11EdgeS005G005082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G005082E0LogArgument q11EdgeS005G005082E0LogK q11EdgeS005G005082E0LogPositive q11EdgeS005G005082E0LogValue q11EdgeS005G005082E0LogK_exact q11EdgeS005G005082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082E0LogArgument = N3.frac (373583904763758171543991786592751935881201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (127003709306597597437112105862930025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 127003709306597597437112105862930025000000 < (373583904763758171543991786592751935881201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G005082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082E0LogPositive.lo = N3.frac (1186292046165) (1099511627776) := by simp only [q11EdgeS005G005082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G005082E0LogPositive.hi = N3.frac (1186292046275) (1099511627776) := by simp only [q11EdgeS005G005082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G005082E0LogValue.lo = N3.frac (1186292046165) (1099511627776) := by simp only [q11EdgeS005G005082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G005082E0LogValue.hi = N3.frac (1186292046275) (1099511627776) := by simp only [q11EdgeS005G005082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1186292046165 : Int) * 1099511627776 = (1186292046165 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G005082E0LogPositive.lo = q11EdgeS005G005082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1186292046275 : Int) * 1099511627776 = (1186292046275 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G005082E0LogPositive.hi = q11EdgeS005G005082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G005082E0AtanMagnitude : Rat := ((457792355160111760601 : Rat) / 404981560470000000000)
def q11EdgeS005G005082E0AtanReduced : Rat := ((404981560470000000000 : Rat) / 457792355160111760601)
def q11EdgeS005G005082E0AtanRatio : Rat := ((246549176399664718197 : Rat) / 3046114102050447042404)
def q11EdgeS005G005082E0AtanDown : Rat := ((2781040011 : Rat) / 34359738368)
def q11EdgeS005G005082E0AtanUp : Rat := ((88993280353 : Rat) / 1099511627776)
def q11EdgeS005G005082E0AtanIndex : Nat := 3
theorem q11EdgeS005G005082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G005082E0AtanArgument = q11EdgeS005G005082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G005082E0AtanArgument = N3.frac (457792355160111760601) (404981560470000000000) := by simp only [q11EdgeS005G005082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 404981560470000000000 ≤ (457792355160111760601 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G005082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G005082E0AtanMagnitude = N3.frac (457792355160111760601) (404981560470000000000) := by simp only [q11EdgeS005G005082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (457792355160111760601 : Int) * 404981560470000000000 = (457792355160111760601 : Int) * 404981560470000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G005082E0AtanArgument = q11EdgeS005G005082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G005082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G005082E0AtanMagnitude = q11EdgeS005G005082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G005082E0AtanMagnitude = N3.frac (457792355160111760601) (404981560470000000000) := by simp only [q11EdgeS005G005082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 404981560470000000000 < (457792355160111760601 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G005082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (457792355160111760601 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (457792355160111760601 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 404981560470000000000 * (457792355160111760601 : Int) = (404981560470000000000 : Int) * 1 * (457792355160111760601 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G005082E0AtanMagnitude) = N3.frac (404981560470000000000) (457792355160111760601) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G005082E0AtanReduced = N3.frac (404981560470000000000) (457792355160111760601) := by simp only [q11EdgeS005G005082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (457792355160111760601 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (457792355160111760601 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (404981560470000000000 : Int) * 457792355160111760601 = (404981560470000000000 : Int) * 457792355160111760601 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G005082E0AtanMagnitude) = q11EdgeS005G005082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G005082E0AtanIndex_exact : atIdx q11EdgeS005G005082E0AtanReduced = q11EdgeS005G005082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G005082E0AtanReduced = N3.frac (404981560470000000000) (457792355160111760601) := by simp only [q11EdgeS005G005082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (457792355160111760601 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 457792355160111760601 ≤ (404981560470000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G005082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (457792355160111760601 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 457792355160111760601 ≤ (404981560470000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G005082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (457792355160111760601 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 457792355160111760601 ≤ (404981560470000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G005082E0AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G005082E0AtanIndex]
theorem q11EdgeS005G005082E0AtanRatio_exact : (q11EdgeS005G005082E0AtanReduced - (q11EdgeS005G005082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G005082E0AtanReduced * ((q11EdgeS005G005082E0AtanIndex : Rat) / 4)) = q11EdgeS005G005082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G005082E0AtanReduced = N3.frac (404981560470000000000) (457792355160111760601) := by simp only [q11EdgeS005G005082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G005082E0AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G005082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G005082E0AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G005082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (457792355160111760601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1831169420640447042404 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((404981560470000000000 : Int) * 4 - (3 : Int) * 457792355160111760601) * (1831169420640447042404 : Int) = (246549176399664718197 : Int) * 457792355160111760601 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G005082E0AtanReduced - ((q11EdgeS005G005082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (246549176399664718197) (1831169420640447042404) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (457792355160111760601 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (457792355160111760601 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (404981560470000000000 : Int) * (3 : Int) * (457792355160111760601 : Int) = (303736170352500000000 : Int) * 457792355160111760601 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082E0AtanReduced * ((q11EdgeS005G005082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (303736170352500000000) (457792355160111760601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (457792355160111760601 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (457792355160111760601 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 457792355160111760601 + (303736170352500000000 : Int) * 1) * (457792355160111760601 : Int) = (761528525512611760601 : Int) * 1 * 457792355160111760601 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G005082E0AtanReduced * ((q11EdgeS005G005082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (761528525512611760601) (457792355160111760601) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1831169420640447042404 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (457792355160111760601 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3046114102050447042404 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (761528525512611760601 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (246549176399664718197 : Int) * 457792355160111760601 * (3046114102050447042404 : Int) = (246549176399664718197 : Int) * 1831169420640447042404 * (761528525512611760601 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G005082E0AtanReduced - ((q11EdgeS005G005082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G005082E0AtanReduced * ((q11EdgeS005G005082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (246549176399664718197) (3046114102050447042404) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G005082E0AtanRatio = N3.frac (246549176399664718197) (3046114102050447042404) := by simp only [q11EdgeS005G005082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (3046114102050447042404 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3046114102050447042404 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (246549176399664718197 : Int) * 3046114102050447042404 = (246549176399664718197 : Int) * 3046114102050447042404 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G005082E0AtanReduced - ((q11EdgeS005G005082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G005082E0AtanReduced * ((q11EdgeS005G005082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G005082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G005082E0AtanDown_exact : rdn q11EdgeS005G005082E0AtanRatio = q11EdgeS005G005082E0AtanDown := by
  have hBridge1 : q11EdgeS005G005082E0AtanRatio = N3.frac (246549176399664718197) (3046114102050447042404) := by simp only [q11EdgeS005G005082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3046114102050447042404 : Nat) := by decide +kernel
  have hInt3 : (88993280352 : Int) * 3046114102050447042404 ≤ (246549176399664718197 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (246549176399664718197 : Int) * 1099511627776 < ((88993280352 : Int)+1) * 3046114102050447042404 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G005082E0AtanRatio) = N3.frac (88993280352) 1099511627776 := root129_rdn_cert (88993280352 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G005082E0AtanDown = N3.frac (2781040011) (34359738368) := by simp only [q11EdgeS005G005082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (88993280352 : Int) * 34359738368 = (2781040011 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G005082E0AtanRatio) = q11EdgeS005G005082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G005082E0AtanUp_exact : rup q11EdgeS005G005082E0AtanRatio = q11EdgeS005G005082E0AtanUp := by
  have hBridge1 : q11EdgeS005G005082E0AtanRatio = N3.frac (246549176399664718197) (3046114102050447042404) := by simp only [q11EdgeS005G005082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3046114102050447042404 : Nat) := by decide +kernel
  have hInt3 : ((88993280353 : Int)-1) * 3046114102050447042404 < (246549176399664718197 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (246549176399664718197 : Int) * 1099511627776 ≤ (88993280353 : Int) * 3046114102050447042404 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G005082E0AtanRatio) = N3.frac (88993280353) 1099511627776 := root129_rup_cert (88993280353 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G005082E0AtanUp = N3.frac (88993280353) (1099511627776) := by simp only [q11EdgeS005G005082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (88993280353 : Int) * 1099511627776 = (88993280353 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G005082E0AtanRatio) = q11EdgeS005G005082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G005082E0AtanH0 : Rat := ((881076308075611513758445218247959575881238312355728637112304802565077190137787835607339307654857745775586133 : Rat) / (385 * 2 ^ 350))
def q11EdgeS005G005082E0AtanH1 : Rat := ((745001357909952724772919700352927815710484925948644682449320493237710244234429912768201 : Rat) / (1155 * 2 ^ 280))
def q11EdgeS005G005082E0AtanH2 : Rat := ((126113962375231633669825029167273175124233732969642281082577166693 : Rat) / (385 * 2 ^ 210))
def q11EdgeS005G005082E0AtanH3 : Rat := ((15254061019839217837451014511679369105268311 : Rat) / (77 * 2 ^ 140))
def q11EdgeS005G005082E0AtanH4 : Rat := ((12916900176006478416575 : Rat) / (99 * 2 ^ 70))
def q11EdgeS005G005082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G005082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G005082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G005082E0AtanP1 : Rat := ((7734183542782880121 : Rat) / (1 * 2 ^ 70))
def q11EdgeS005G005082E0AtanP2 : Rat := ((59817595073453542859007238447856974641 : Rat) / (1 * 2 ^ 140))
def q11EdgeS005G005082E0AtanP3 : Rat := ((462640259385954678350759723583623311214267678919640011561 : Rat) / (1 * 2 ^ 210))
def q11EdgeS005G005082E0AtanP4 : Rat := ((3578144680371653561505897141624687527162006689384666655378772850589317078881 : Rat) / (1 * 2 ^ 280))
def q11EdgeS005G005082E0AtanP5 : Rat := ((27674027700626551759049460873900319109917759612584577536774968003891920142601825452523723824601 : Rat) / (1 * 2 ^ 350))
def q11EdgeS005G005082E0AtanP6 : Rat := ((214036009604703425857875356471830190182417872935874963613496984478001749614347366386228141533875001579916213656721 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS005G005082E0AtanH6_exact : hsum (-q11EdgeS005G005082E0AtanDown ^ 2) 6 0 = q11EdgeS005G005082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G005082E0AtanDown = N3.frac (2781040011) (34359738368) := by simp only [q11EdgeS005G005082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2781040011 : Int) * (2781040011 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (7734183542782880121 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanDown) = N3.frac (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082E0AtanDown ^ 2) = (q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanDown) := pow_two q11EdgeS005G005082E0AtanDown
  have hBridge8 : (q11EdgeS005G005082E0AtanDown ^ 2) = N3.frac (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082E0AtanDown ^ 2)) = N3.frac (-7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G005082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G005082E0AtanH5_exact : hsum (-q11EdgeS005G005082E0AtanDown ^ 2) 5 1 = q11EdgeS005G005082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G005082E0AtanDown = N3.frac (2781040011) (34359738368) := by simp only [q11EdgeS005G005082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2781040011 : Int) * (2781040011 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (7734183542782880121 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanDown) = N3.frac (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082E0AtanDown ^ 2) = (q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanDown) := pow_two q11EdgeS005G005082E0AtanDown
  have hBridge8 : (q11EdgeS005G005082E0AtanDown ^ 2) = N3.frac (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082E0AtanDown ^ 2)) = N3.frac (-7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-7734183542782880121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G005082E0AtanDown ^ 2)) * q11EdgeS005G005082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G005082E0AtanDown ^ 2)) * q11EdgeS005G005082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G005082E0AtanDown ^ 2)) * q11EdgeS005G005082E0AtanH6)) = q11EdgeS005G005082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082E0AtanDown ^ 2) 5 0 q11EdgeS005G005082E0AtanH6 q11EdgeS005G005082E0AtanH5 q11EdgeS005G005082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_384dd6038ed26f8c : q11EdgeS005G005082E0AtanH4 = N3.frac (12916900176006478416575) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS005G005082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082E0AtanH4_exact : hsum (-q11EdgeS005G005082E0AtanDown ^ 2) 4 2 = q11EdgeS005G005082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G005082E0AtanDown = N3.frac (2781040011) (34359738368) := by simp only [q11EdgeS005G005082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2781040011 : Int) * (2781040011 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (7734183542782880121 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanDown) = N3.frac (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082E0AtanDown ^ 2) = (q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanDown) := pow_two q11EdgeS005G005082E0AtanDown
  have hBridge8 : (q11EdgeS005G005082E0AtanDown ^ 2) = N3.frac (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082E0AtanDown ^ 2)) = N3.frac (-7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082E0AtanH4 = N3.frac (12916900176006478416575) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_384dd6038ed26f8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7734183542782880121 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-7734183542782880121 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G005082E0AtanDown ^ 2)) * q11EdgeS005G005082E0AtanH5) = N3.frac (-7734183542782880121) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-7734183542782880121 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12916900176006478416575 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G005082E0AtanDown ^ 2)) * q11EdgeS005G005082E0AtanH5)) = N3.frac (12916900176006478416575) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12916900176006478416575 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12916900176006478416575 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G005082E0AtanDown ^ 2)) * q11EdgeS005G005082E0AtanH5)) = q11EdgeS005G005082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082E0AtanDown ^ 2) 4 1 q11EdgeS005G005082E0AtanH5 q11EdgeS005G005082E0AtanH4 q11EdgeS005G005082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3d8d39e4bd64e6ad : q11EdgeS005G005082E0AtanH3 = N3.frac (15254061019839217837451014511679369105268311) (((77 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS005G005082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082E0AtanH3_exact : hsum (-q11EdgeS005G005082E0AtanDown ^ 2) 3 3 = q11EdgeS005G005082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G005082E0AtanDown = N3.frac (2781040011) (34359738368) := by simp only [q11EdgeS005G005082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2781040011 : Int) * (2781040011 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (7734183542782880121 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanDown) = N3.frac (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082E0AtanDown ^ 2) = (q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanDown) := pow_two q11EdgeS005G005082E0AtanDown
  have hBridge8 : (q11EdgeS005G005082E0AtanDown ^ 2) = N3.frac (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082E0AtanDown ^ 2)) = N3.frac (-7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082E0AtanH3 = N3.frac (15254061019839217837451014511679369105268311) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_3d8d39e4bd64e6ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082E0AtanH4 = N3.frac (12916900176006478416575) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_384dd6038ed26f8c
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7734183542782880121 : Int) * (12916900176006478416575 : Int) * (((11 * 2 ^ 140 : Nat) : Int) : Int) = (-11100186307226510336398828680911347156175 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082E0AtanDown ^ 2)) * q11EdgeS005G005082E0AtanH4) = N3.frac (-11100186307226510336398828680911347156175) (((11 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 140 : Nat) : Int) + (-11100186307226510336398828680911347156175 : Int) * 7) * (((77 * 2 ^ 140 : Nat) : Int) : Int) = (15254061019839217837451014511679369105268311 : Int) * 7 * ((11 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G005082E0AtanDown ^ 2)) * q11EdgeS005G005082E0AtanH4)) = N3.frac (15254061019839217837451014511679369105268311) (((77 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15254061019839217837451014511679369105268311 : Int) * ((77 * 2 ^ 140 : Nat) : Int) = (15254061019839217837451014511679369105268311 : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G005082E0AtanDown ^ 2)) * q11EdgeS005G005082E0AtanH4)) = q11EdgeS005G005082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082E0AtanDown ^ 2) 3 2 q11EdgeS005G005082E0AtanH4 q11EdgeS005G005082E0AtanH3 q11EdgeS005G005082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_911be290433de15c : q11EdgeS005G005082E0AtanH2 = N3.frac (126113962375231633669825029167273175124233732969642281082577166693) (((385 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS005G005082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082E0AtanH2_exact : hsum (-q11EdgeS005G005082E0AtanDown ^ 2) 2 4 = q11EdgeS005G005082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G005082E0AtanDown = N3.frac (2781040011) (34359738368) := by simp only [q11EdgeS005G005082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2781040011 : Int) * (2781040011 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (7734183542782880121 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanDown) = N3.frac (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082E0AtanDown ^ 2) = (q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanDown) := pow_two q11EdgeS005G005082E0AtanDown
  have hBridge8 : (q11EdgeS005G005082E0AtanDown ^ 2) = N3.frac (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082E0AtanDown ^ 2)) = N3.frac (-7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082E0AtanH2 = N3.frac (126113962375231633669825029167273175124233732969642281082577166693) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_911be290433de15c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082E0AtanH3 = N3.frac (15254061019839217837451014511679369105268311) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_3d8d39e4bd64e6ad
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-7734183542782880121 : Int) * (15254061019839217837451014511679369105268311 : Int) * (((77 * 2 ^ 210 : Nat) : Int) : Int) = (-117977707700246315221519577928562751887385736828673679053145631 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082E0AtanDown ^ 2)) * q11EdgeS005G005082E0AtanH3) = N3.frac (-117977707700246315221519577928562751887385736828673679053145631) (((77 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 210 : Nat) : Int) + (-117977707700246315221519577928562751887385736828673679053145631 : Int) * 5) * (((385 * 2 ^ 210 : Nat) : Int) : Int) = (126113962375231633669825029167273175124233732969642281082577166693 : Int) * 5 * ((77 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G005082E0AtanDown ^ 2)) * q11EdgeS005G005082E0AtanH3)) = N3.frac (126113962375231633669825029167273175124233732969642281082577166693) (((385 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (126113962375231633669825029167273175124233732969642281082577166693 : Int) * ((385 * 2 ^ 210 : Nat) : Int) = (126113962375231633669825029167273175124233732969642281082577166693 : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G005082E0AtanDown ^ 2)) * q11EdgeS005G005082E0AtanH3)) = q11EdgeS005G005082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082E0AtanDown ^ 2) 2 3 q11EdgeS005G005082E0AtanH3 q11EdgeS005G005082E0AtanH2 q11EdgeS005G005082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d4dc167e6acb1ab9 : q11EdgeS005G005082E0AtanH1 = N3.frac (745001357909952724772919700352927815710484925948644682449320493237710244234429912768201) (((1155 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS005G005082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082E0AtanH1_exact : hsum (-q11EdgeS005G005082E0AtanDown ^ 2) 1 5 = q11EdgeS005G005082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G005082E0AtanDown = N3.frac (2781040011) (34359738368) := by simp only [q11EdgeS005G005082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2781040011 : Int) * (2781040011 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (7734183542782880121 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanDown) = N3.frac (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082E0AtanDown ^ 2) = (q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanDown) := pow_two q11EdgeS005G005082E0AtanDown
  have hBridge8 : (q11EdgeS005G005082E0AtanDown ^ 2) = N3.frac (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082E0AtanDown ^ 2)) = N3.frac (-7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082E0AtanH1 = N3.frac (745001357909952724772919700352927815710484925948644682449320493237710244234429912768201) (((1155 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_d4dc167e6acb1ab9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082E0AtanH2 = N3.frac (126113962375231633669825029167273175124233732969642281082577166693) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_911be290433de15c
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7734183542782880121 : Int) * (126113962375231633669825029167273175124233732969642281082577166693 : Int) * (((385 * 2 ^ 280 : Nat) : Int) : Int) = (-975388532317655843691044591375654448947235695476344410875761503922635189858453009853 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082E0AtanDown ^ 2)) * q11EdgeS005G005082E0AtanH2) = N3.frac (-975388532317655843691044591375654448947235695476344410875761503922635189858453009853) (((385 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 280 : Nat) : Int) + (-975388532317655843691044591375654448947235695476344410875761503922635189858453009853 : Int) * 3) * (((1155 * 2 ^ 280 : Nat) : Int) : Int) = (745001357909952724772919700352927815710484925948644682449320493237710244234429912768201 : Int) * 3 * ((385 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G005082E0AtanDown ^ 2)) * q11EdgeS005G005082E0AtanH2)) = N3.frac (745001357909952724772919700352927815710484925948644682449320493237710244234429912768201) (((1155 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (745001357909952724772919700352927815710484925948644682449320493237710244234429912768201 : Int) * ((1155 * 2 ^ 280 : Nat) : Int) = (745001357909952724772919700352927815710484925948644682449320493237710244234429912768201 : Int) * ((1155 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G005082E0AtanDown ^ 2)) * q11EdgeS005G005082E0AtanH2)) = q11EdgeS005G005082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082E0AtanDown ^ 2) 1 4 q11EdgeS005G005082E0AtanH2 q11EdgeS005G005082E0AtanH1 q11EdgeS005G005082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d683879ec025a25a : q11EdgeS005G005082E0AtanH0 = N3.frac (881076308075611513758445218247959575881238312355728637112304802565077190137787835607339307654857745775586133) (((385 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS005G005082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082E0AtanH0_exact : hsum (-q11EdgeS005G005082E0AtanDown ^ 2) 0 6 = q11EdgeS005G005082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G005082E0AtanDown = N3.frac (2781040011) (34359738368) := by simp only [q11EdgeS005G005082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2781040011 : Int) * (2781040011 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (7734183542782880121 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanDown) = N3.frac (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082E0AtanDown ^ 2) = (q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanDown) := pow_two q11EdgeS005G005082E0AtanDown
  have hBridge8 : (q11EdgeS005G005082E0AtanDown ^ 2) = N3.frac (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082E0AtanDown ^ 2)) = N3.frac (-7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082E0AtanH0 = N3.frac (881076308075611513758445218247959575881238312355728637112304802565077190137787835607339307654857745775586133) (((385 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_d683879ec025a25a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082E0AtanH1 = N3.frac (745001357909952724772919700352927815710484925948644682449320493237710244234429912768201) (((1155 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_d4dc167e6acb1ab9
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7734183542782880121 : Int) * (745001357909952724772919700352927815710484925948644682449320493237710244234429912768201 : Int) * (((385 * 2 ^ 350 : Nat) : Int) : Int) = (-1920659080566018211720826443343896325439208474059595526666900598888117156278815499617835292540643547944107 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1155 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082E0AtanDown ^ 2)) * q11EdgeS005G005082E0AtanH1) = N3.frac (-1920659080566018211720826443343896325439208474059595526666900598888117156278815499617835292540643547944107) (((385 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 350 : Nat) : Int) + (-1920659080566018211720826443343896325439208474059595526666900598888117156278815499617835292540643547944107 : Int) * 1) * (((385 * 2 ^ 350 : Nat) : Int) : Int) = (881076308075611513758445218247959575881238312355728637112304802565077190137787835607339307654857745775586133 : Int) * 1 * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G005082E0AtanDown ^ 2)) * q11EdgeS005G005082E0AtanH1)) = N3.frac (881076308075611513758445218247959575881238312355728637112304802565077190137787835607339307654857745775586133) (((385 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (881076308075611513758445218247959575881238312355728637112304802565077190137787835607339307654857745775586133 : Int) * ((385 * 2 ^ 350 : Nat) : Int) = (881076308075611513758445218247959575881238312355728637112304802565077190137787835607339307654857745775586133 : Int) * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G005082E0AtanDown ^ 2)) * q11EdgeS005G005082E0AtanH1)) = q11EdgeS005G005082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082E0AtanDown ^ 2) 0 5 q11EdgeS005G005082E0AtanH1 q11EdgeS005G005082E0AtanH0 q11EdgeS005G005082E0AtanH1_exact hBridge33
theorem q11EdgeS005G005082E0AtanP0_exact : (q11EdgeS005G005082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G005082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G005082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G005082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9a79ddc71de18327 : q11EdgeS005G005082E0AtanP1 = N3.frac (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS005G005082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082E0AtanP1_exact : (q11EdgeS005G005082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G005082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G005082E0AtanP1 = N3.frac (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_9a79ddc71de18327
  have hBridge2 : q11EdgeS005G005082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082E0AtanDown = N3.frac (2781040011) (34359738368) := by simp only [q11EdgeS005G005082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2781040011 : Int) * (2781040011 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (7734183542782880121 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanDown) = N3.frac (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082E0AtanDown ^ 2) = (q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanDown) := pow_two q11EdgeS005G005082E0AtanDown
  have hBridge10 : (q11EdgeS005G005082E0AtanDown ^ 2) = N3.frac (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7734183542782880121 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (7734183542782880121 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082E0AtanP0 * (q11EdgeS005G005082E0AtanDown ^ 2)) = N3.frac (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7734183542782880121 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (7734183542782880121 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082E0AtanP0 * (q11EdgeS005G005082E0AtanDown ^ 2)) = q11EdgeS005G005082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082E0AtanDown ^ 2) 0 q11EdgeS005G005082E0AtanP0 q11EdgeS005G005082E0AtanP1 q11EdgeS005G005082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6511182cadb8b8bc : q11EdgeS005G005082E0AtanP2 = N3.frac (59817595073453542859007238447856974641) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS005G005082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082E0AtanP2_exact : (q11EdgeS005G005082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G005082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G005082E0AtanP2 = N3.frac (59817595073453542859007238447856974641) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_6511182cadb8b8bc
  have hBridge2 : q11EdgeS005G005082E0AtanP1 = N3.frac (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_9a79ddc71de18327
  have hBridge3 : q11EdgeS005G005082E0AtanDown = N3.frac (2781040011) (34359738368) := by simp only [q11EdgeS005G005082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2781040011 : Int) * (2781040011 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (7734183542782880121 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanDown) = N3.frac (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082E0AtanDown ^ 2) = (q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanDown) := pow_two q11EdgeS005G005082E0AtanDown
  have hBridge10 : (q11EdgeS005G005082E0AtanDown ^ 2) = N3.frac (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7734183542782880121 : Int) * (7734183542782880121 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (59817595073453542859007238447856974641 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082E0AtanP1 * (q11EdgeS005G005082E0AtanDown ^ 2)) = N3.frac (59817595073453542859007238447856974641) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59817595073453542859007238447856974641 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (59817595073453542859007238447856974641 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082E0AtanP1 * (q11EdgeS005G005082E0AtanDown ^ 2)) = q11EdgeS005G005082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082E0AtanDown ^ 2) 1 q11EdgeS005G005082E0AtanP1 q11EdgeS005G005082E0AtanP2 q11EdgeS005G005082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4f932ea599a14455 : q11EdgeS005G005082E0AtanP3 = N3.frac (462640259385954678350759723583623311214267678919640011561) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS005G005082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082E0AtanP3_exact : (q11EdgeS005G005082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G005082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G005082E0AtanP3 = N3.frac (462640259385954678350759723583623311214267678919640011561) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_4f932ea599a14455
  have hBridge2 : q11EdgeS005G005082E0AtanP2 = N3.frac (59817595073453542859007238447856974641) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_6511182cadb8b8bc
  have hBridge3 : q11EdgeS005G005082E0AtanDown = N3.frac (2781040011) (34359738368) := by simp only [q11EdgeS005G005082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2781040011 : Int) * (2781040011 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (7734183542782880121 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanDown) = N3.frac (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082E0AtanDown ^ 2) = (q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanDown) := pow_two q11EdgeS005G005082E0AtanDown
  have hBridge10 : (q11EdgeS005G005082E0AtanDown ^ 2) = N3.frac (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59817595073453542859007238447856974641 : Int) * (7734183542782880121 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (462640259385954678350759723583623311214267678919640011561 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082E0AtanP2 * (q11EdgeS005G005082E0AtanDown ^ 2)) = N3.frac (462640259385954678350759723583623311214267678919640011561) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (462640259385954678350759723583623311214267678919640011561 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (462640259385954678350759723583623311214267678919640011561 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082E0AtanP2 * (q11EdgeS005G005082E0AtanDown ^ 2)) = q11EdgeS005G005082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082E0AtanDown ^ 2) 2 q11EdgeS005G005082E0AtanP2 q11EdgeS005G005082E0AtanP3 q11EdgeS005G005082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6a12c20a25964979 : q11EdgeS005G005082E0AtanP4 = N3.frac (3578144680371653561505897141624687527162006689384666655378772850589317078881) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS005G005082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082E0AtanP4_exact : (q11EdgeS005G005082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G005082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G005082E0AtanP4 = N3.frac (3578144680371653561505897141624687527162006689384666655378772850589317078881) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_6a12c20a25964979
  have hBridge2 : q11EdgeS005G005082E0AtanP3 = N3.frac (462640259385954678350759723583623311214267678919640011561) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_4f932ea599a14455
  have hBridge3 : q11EdgeS005G005082E0AtanDown = N3.frac (2781040011) (34359738368) := by simp only [q11EdgeS005G005082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2781040011 : Int) * (2781040011 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (7734183542782880121 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanDown) = N3.frac (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082E0AtanDown ^ 2) = (q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanDown) := pow_two q11EdgeS005G005082E0AtanDown
  have hBridge10 : (q11EdgeS005G005082E0AtanDown ^ 2) = N3.frac (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (462640259385954678350759723583623311214267678919640011561 : Int) * (7734183542782880121 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (3578144680371653561505897141624687527162006689384666655378772850589317078881 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082E0AtanP3 * (q11EdgeS005G005082E0AtanDown ^ 2)) = N3.frac (3578144680371653561505897141624687527162006689384666655378772850589317078881) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3578144680371653561505897141624687527162006689384666655378772850589317078881 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (3578144680371653561505897141624687527162006689384666655378772850589317078881 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082E0AtanP3 * (q11EdgeS005G005082E0AtanDown ^ 2)) = q11EdgeS005G005082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082E0AtanDown ^ 2) 3 q11EdgeS005G005082E0AtanP3 q11EdgeS005G005082E0AtanP4 q11EdgeS005G005082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_be5ec6d22f0ecc31 : q11EdgeS005G005082E0AtanP5 = N3.frac (27674027700626551759049460873900319109917759612584577536774968003891920142601825452523723824601) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS005G005082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082E0AtanP5_exact : (q11EdgeS005G005082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G005082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G005082E0AtanP5 = N3.frac (27674027700626551759049460873900319109917759612584577536774968003891920142601825452523723824601) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_be5ec6d22f0ecc31
  have hBridge2 : q11EdgeS005G005082E0AtanP4 = N3.frac (3578144680371653561505897141624687527162006689384666655378772850589317078881) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_6a12c20a25964979
  have hBridge3 : q11EdgeS005G005082E0AtanDown = N3.frac (2781040011) (34359738368) := by simp only [q11EdgeS005G005082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2781040011 : Int) * (2781040011 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (7734183542782880121 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanDown) = N3.frac (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082E0AtanDown ^ 2) = (q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanDown) := pow_two q11EdgeS005G005082E0AtanDown
  have hBridge10 : (q11EdgeS005G005082E0AtanDown ^ 2) = N3.frac (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3578144680371653561505897141624687527162006689384666655378772850589317078881 : Int) * (7734183542782880121 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (27674027700626551759049460873900319109917759612584577536774968003891920142601825452523723824601 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082E0AtanP4 * (q11EdgeS005G005082E0AtanDown ^ 2)) = N3.frac (27674027700626551759049460873900319109917759612584577536774968003891920142601825452523723824601) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27674027700626551759049460873900319109917759612584577536774968003891920142601825452523723824601 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (27674027700626551759049460873900319109917759612584577536774968003891920142601825452523723824601 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082E0AtanP4 * (q11EdgeS005G005082E0AtanDown ^ 2)) = q11EdgeS005G005082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082E0AtanDown ^ 2) 4 q11EdgeS005G005082E0AtanP4 q11EdgeS005G005082E0AtanP5 q11EdgeS005G005082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_be5a2936fcfe67fc : q11EdgeS005G005082E0AtanP6 = N3.frac (214036009604703425857875356471830190182417872935874963613496984478001749614347366386228141533875001579916213656721) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS005G005082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082E0AtanP6_exact : (q11EdgeS005G005082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G005082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G005082E0AtanP6 = N3.frac (214036009604703425857875356471830190182417872935874963613496984478001749614347366386228141533875001579916213656721) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_be5a2936fcfe67fc
  have hBridge2 : q11EdgeS005G005082E0AtanP5 = N3.frac (27674027700626551759049460873900319109917759612584577536774968003891920142601825452523723824601) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_be5ec6d22f0ecc31
  have hBridge3 : q11EdgeS005G005082E0AtanDown = N3.frac (2781040011) (34359738368) := by simp only [q11EdgeS005G005082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2781040011 : Int) * (2781040011 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (7734183542782880121 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanDown) = N3.frac (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082E0AtanDown ^ 2) = (q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanDown) := pow_two q11EdgeS005G005082E0AtanDown
  have hBridge10 : (q11EdgeS005G005082E0AtanDown ^ 2) = N3.frac (7734183542782880121) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27674027700626551759049460873900319109917759612584577536774968003891920142601825452523723824601 : Int) * (7734183542782880121 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (214036009604703425857875356471830190182417872935874963613496984478001749614347366386228141533875001579916213656721 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082E0AtanP5 * (q11EdgeS005G005082E0AtanDown ^ 2)) = N3.frac (214036009604703425857875356471830190182417872935874963613496984478001749614347366386228141533875001579916213656721) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (214036009604703425857875356471830190182417872935874963613496984478001749614347366386228141533875001579916213656721 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (214036009604703425857875356471830190182417872935874963613496984478001749614347366386228141533875001579916213656721 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082E0AtanP5 * (q11EdgeS005G005082E0AtanDown ^ 2)) = q11EdgeS005G005082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082E0AtanDown ^ 2) 5 q11EdgeS005G005082E0AtanP5 q11EdgeS005G005082E0AtanP6 q11EdgeS005G005082E0AtanP5_exact hBridge19
def q11EdgeS005G005082E0AtanSeries : QI := ⟨((37606577353086284310023281534464709491200808566304237042444535219465776914869625427206739956466780799535652603856664666717678294437539399621 : Rat) / (5005 * 2 ^ 455)), ((37606577353510241542753075601498511147130588271875943402028656600167843093349385853291924695017320899556306309455700655896628622306027190331 : Rat) / (5005 * 2 ^ 455))⟩
def q11EdgeS005G005082E0AtanShifted : QI := ⟨((32162446511066577386928231263840088412195473520205942058752536120874731368700558631012383206055206231970455629761771902852679729599252885373415051124992693 : Rat) / (477313995361328125 * 2 ^ 455)), ((32162446511107009099383545521210707161269579594525502833028548368152257234314352414895312959557814278084456402269277460849410269847201165225456258170295627 : Rat) / (477313995361328125 * 2 ^ 455))⟩
def q11EdgeS005G005082E0AtanPositive : QI := ⟨((37592028213876127751780341538921802113709193010626954118179419369724069662684260008431884348248976533078812239503826638284562367690443023858885940371712693 : Rat) / (477313995361328125 * 2 ^ 455)), ((37592028213916559464457691185397615716738338492812693035426621497997690919637705797130432976080659079085854162452151693695331996112180501742991397975561547 : Rat) / (477313995361328125 * 2 ^ 455))⟩
def q11EdgeS005G005082E0AtanValue : QI := ⟨((930772168783 : Rat) / 1099511627776), ((930772168785 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_dea79ac773676dca : q11EdgeS005G005082E0AtanSeries.lo = N3.frac (37606577353086284310023281534464709491200808566304237042444535219465776914869625427206739956466780799535652603856664666717678294437539399621) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G005082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3b3bec9221ba0207 : q11EdgeS005G005082E0AtanSeries.hi = N3.frac (37606577353510241542753075601498511147130588271875943402028656600167843093349385853291924695017320899556306309455700655896628622306027190331) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G005082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082E0AtanSeries_exact : atser q11EdgeS005G005082E0AtanRatio = q11EdgeS005G005082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G005082E0AtanRatio q11EdgeS005G005082E0AtanDown q11EdgeS005G005082E0AtanUp q11EdgeS005G005082E0AtanH0 q11EdgeS005G005082E0AtanP6 q11EdgeS005G005082E0AtanSeries
    q11EdgeS005G005082E0AtanDown_exact q11EdgeS005G005082E0AtanUp_exact q11EdgeS005G005082E0AtanH0_exact q11EdgeS005G005082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082E0AtanDown = N3.frac (2781040011) (34359738368) := by simp only [q11EdgeS005G005082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082E0AtanUp = N3.frac (88993280353) (1099511627776) := by simp only [q11EdgeS005G005082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G005082E0AtanH0 = N3.frac (881076308075611513758445218247959575881238312355728637112304802565077190137787835607339307654857745775586133) (((385 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_d683879ec025a25a
  have hBridge7 : q11EdgeS005G005082E0AtanP6 = N3.frac (214036009604703425857875356471830190182417872935874963613496984478001749614347366386228141533875001579916213656721) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_be5a2936fcfe67fc
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (34359738368 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 34359738368 ≤ (2781040011 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G005082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (2781040011 : Int) * (881076308075611513758445218247959575881238312355728637112304802565077190137787835607339307654857745775586133 : Int) * (((385 * 2 ^ 385 : Nat) : Int) : Int) = (2450308465502438033054513141099202899636314330887397004867819156360935097076642573853101099841197969515171262849767463 : Int) * 34359738368 * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanH0) = N3.frac (2450308465502438033054513141099202899636314330887397004867819156360935097076642573853101099841197969515171262849767463) (((385 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2781040011 : Int) * (214036009604703425857875356471830190182417872935874963613496984478001749614347366386228141533875001579916213656721 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (595242706505460521099523365799047553295043493356182311102304253461168815005503845572576940979877291266435204206965720063931 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanP6) = N3.frac (595242706505460521099523365799047553295043493356182311102304253461168815005503845572576940979877291266435204206965720063931) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (595242706505460521099523365799047553295043493356182311102304253461168815005503845572576940979877291266435204206965720063931 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (595242706505460521099523365799047553295043493356182311102304253461168815005503845572576940979877291266435204206965720063931 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanP6) / (13 : Rat)) = N3.frac (595242706505460521099523365799047553295043493356182311102304253461168815005503845572576940979877291266435204206965720063931) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((2450308465502438033054513141099202899636314330887397004867819156360935097076642573853101099841197969515171262849767463 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (595242706505460521099523365799047553295043493356182311102304253461168815005503845572576940979877291266435204206965720063931 : Int) * ((385 * 2 ^ 385 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (37606577353086284310023281534464709491200808566304237042444535219465776914869625427206739956466780799535652603856664666717678294437539399621 : Int) * ((385 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanH0) - ((q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanP6) / (13 : Rat))) = N3.frac (37606577353086284310023281534464709491200808566304237042444535219465776914869625427206739956466780799535652603856664666717678294437539399621) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((2450308465502438033054513141099202899636314330887397004867819156360935097076642573853101099841197969515171262849767463 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (595242706505460521099523365799047553295043493356182311102304253461168815005503845572576940979877291266435204206965720063931 : Int) * ((385 * 2 ^ 385 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (37606577353086742646907290739065956124192473832920274225934419479845325689144790527194294194427871683780207109370939821824917658041988626491 : Int) * ((385 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanH0) + ((q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanP6) / (13 : Rat))) = N3.frac (37606577353086742646907290739065956124192473832920274225934419479845325689144790527194294194427871683780207109370939821824917658041988626491) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((88993280353 : Int) * 34359738368 - (2781040011 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := by decide +kernel
  have hBridge43 : (q11EdgeS005G005082E0AtanUp - q11EdgeS005G005082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((37606577353086742646907290739065956124192473832920274225934419479845325689144790527194294194427871683780207109370939821824917658041988626491 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 455 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (37606577353510241542753075601498511147130588271875943402028656600167843093349385853291924695017320899556306309455700655896628622306027190331 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanH0) + ((q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G005082E0AtanUp - q11EdgeS005G005082E0AtanDown)) = N3.frac (37606577353510241542753075601498511147130588271875943402028656600167843093349385853291924695017320899556306309455700655896628622306027190331) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G005082E0AtanSeries.lo = N3.frac (37606577353086284310023281534464709491200808566304237042444535219465776914869625427206739956466780799535652603856664666717678294437539399621) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_dea79ac773676dca
  have hBridge52 : q11EdgeS005G005082E0AtanSeries.hi = N3.frac (37606577353510241542753075601498511147130588271875943402028656600167843093349385853291924695017320899556306309455700655896628622306027190331) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_3b3bec9221ba0207
  have hInt53 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (37606577353086284310023281534464709491200808566304237042444535219465776914869625427206739956466780799535652603856664666717678294437539399621 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (37606577353086284310023281534464709491200808566304237042444535219465776914869625427206739956466780799535652603856664666717678294437539399621 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanH0) - ((q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanP6) / (13 : Rat))) = q11EdgeS005G005082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (37606577353510241542753075601498511147130588271875943402028656600167843093349385853291924695017320899556306309455700655896628622306027190331 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (37606577353510241542753075601498511147130588271875943402028656600167843093349385853291924695017320899556306309455700655896628622306027190331 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanH0) + ((q11EdgeS005G005082E0AtanDown * q11EdgeS005G005082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G005082E0AtanUp - q11EdgeS005G005082E0AtanDown)) = q11EdgeS005G005082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9b2638632383a305 : q11EdgeS005G005082E0AtanShifted.lo = N3.frac (32162446511066577386928231263840088412195473520205942058752536120874731368700558631012383206055206231970455629761771902852679729599252885373415051124992693) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G005082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_811bfded8b4281c9 : q11EdgeS005G005082E0AtanShifted.hi = N3.frac (32162446511107009099383545521210707161269579594525502833028548368152257234314352414895312959557814278084456402269277460849410269847201165225456258170295627) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G005082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082E0AtanShifted_exact : atanS q11EdgeS005G005082E0AtanReduced = q11EdgeS005G005082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G005082E0AtanReduced q11EdgeS005G005082E0AtanRatio q11EdgeS005G005082E0AtanIndex q11EdgeS005G005082E0AtanSeries q11EdgeS005G005082E0AtanShifted
    q11EdgeS005G005082E0AtanIndex_exact q11EdgeS005G005082E0AtanRatio_exact q11EdgeS005G005082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G005082E0AtanSeries.lo = N3.frac (37606577353086284310023281534464709491200808566304237042444535219465776914869625427206739956466780799535652603856664666717678294437539399621) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_dea79ac773676dca
  have hBridge9 : q11EdgeS005G005082E0AtanSeries.hi = N3.frac (37606577353510241542753075601498511147130588271875943402028656600167843093349385853291924695017320899556306309455700655896628622306027190331) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_3b3bec9221ba0207
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) + (37606577353086284310023281534464709491200808566304237042444535219465776914869625427206739956466780799535652603856664666717678294437539399621 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (32162446511066577386928231263840088412195473520205942058752536120874731368700558631012383206055206231970455629761771902852679729599252885373415051124992693 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G005082E0AtanSeries.lo) = N3.frac (32162446511066577386928231263840088412195473520205942058752536120874731368700558631012383206055206231970455629761771902852679729599252885373415051124992693) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) + (37606577353510241542753075601498511147130588271875943402028656600167843093349385853291924695017320899556306309455700655896628622306027190331 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (32162446511107009099383545521210707161269579594525502833028548368152257234314352414895312959557814278084456402269277460849410269847201165225456258170295627 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G005082E0AtanSeries.hi) = N3.frac (32162446511107009099383545521210707161269579594525502833028548368152257234314352414895312959557814278084456402269277460849410269847201165225456258170295627) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G005082E0AtanShifted.lo = N3.frac (32162446511066577386928231263840088412195473520205942058752536120874731368700558631012383206055206231970455629761771902852679729599252885373415051124992693) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_9b2638632383a305
  have hBridge21 : q11EdgeS005G005082E0AtanShifted.hi = N3.frac (32162446511107009099383545521210707161269579594525502833028548368152257234314352414895312959557814278084456402269277460849410269847201165225456258170295627) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_811bfded8b4281c9
  have hInt22 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (32162446511066577386928231263840088412195473520205942058752536120874731368700558631012383206055206231970455629761771902852679729599252885373415051124992693 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (32162446511066577386928231263840088412195473520205942058752536120874731368700558631012383206055206231970455629761771902852679729599252885373415051124992693 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G005082E0AtanSeries.lo) = q11EdgeS005G005082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (32162446511107009099383545521210707161269579594525502833028548368152257234314352414895312959557814278084456402269277460849410269847201165225456258170295627 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (32162446511107009099383545521210707161269579594525502833028548368152257234314352414895312959557814278084456402269277460849410269847201165225456258170295627 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G005082E0AtanSeries.hi) = q11EdgeS005G005082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G005082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_abada126656d3583 : q11EdgeS005G005082E0AtanPositive.lo = N3.frac (37592028213876127751780341538921802113709193010626954118179419369724069662684260008431884348248976533078812239503826638284562367690443023858885940371712693) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G005082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a702cac39372215b : q11EdgeS005G005082E0AtanPositive.hi = N3.frac (37592028213916559464457691185397615716738338492812693035426621497997690919637705797130432976080659079085854162452151693695331996112180501742991397975561547) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G005082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082E0AtanPositive_exact : atanP q11EdgeS005G005082E0AtanMagnitude = q11EdgeS005G005082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G005082E0AtanMagnitude q11EdgeS005G005082E0AtanReduced q11EdgeS005G005082E0AtanShifted q11EdgeS005G005082E0AtanPositive
    q11EdgeS005G005082E0AtanReduced_exact q11EdgeS005G005082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082E0AtanMagnitude = N3.frac (457792355160111760601) (404981560470000000000) := by simp only [q11EdgeS005G005082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 404981560470000000000 < (457792355160111760601 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G005082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G005082E0AtanShifted.lo = N3.frac (32162446511066577386928231263840088412195473520205942058752536120874731368700558631012383206055206231970455629761771902852679729599252885373415051124992693) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_9b2638632383a305
  have hBridge24 : q11EdgeS005G005082E0AtanShifted.hi = N3.frac (32162446511107009099383545521210707161269579594525502833028548368152257234314352414895312959557814278084456402269277460849410269847201165225456258170295627) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_811bfded8b4281c9
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) - (32162446511107009099383545521210707161269579594525502833028548368152257234314352414895312959557814278084456402269277460849410269847201165225456258170295627 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (37592028213876127751780341538921802113709193010626954118179419369724069662684260008431884348248976533078812239503826638284562367690443023858885940371712693 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G005082E0AtanShifted.hi) = N3.frac (37592028213876127751780341538921802113709193010626954118179419369724069662684260008431884348248976533078812239503826638284562367690443023858885940371712693) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) - (32162446511066577386928231263840088412195473520205942058752536120874731368700558631012383206055206231970455629761771902852679729599252885373415051124992693 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (37592028213916559464457691185397615716738338492812693035426621497997690919637705797130432976080659079085854162452151693695331996112180501742991397975561547 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G005082E0AtanShifted.lo) = N3.frac (37592028213916559464457691185397615716738338492812693035426621497997690919637705797130432976080659079085854162452151693695331996112180501742991397975561547) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G005082E0AtanPositive.lo = N3.frac (37592028213876127751780341538921802113709193010626954118179419369724069662684260008431884348248976533078812239503826638284562367690443023858885940371712693) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_abada126656d3583
  have hBridge46 : q11EdgeS005G005082E0AtanPositive.hi = N3.frac (37592028213916559464457691185397615716738338492812693035426621497997690919637705797130432976080659079085854162452151693695331996112180501742991397975561547) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a702cac39372215b
  have hInt47 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (37592028213876127751780341538921802113709193010626954118179419369724069662684260008431884348248976533078812239503826638284562367690443023858885940371712693 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (37592028213876127751780341538921802113709193010626954118179419369724069662684260008431884348248976533078812239503826638284562367690443023858885940371712693 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G005082E0AtanShifted.hi) = q11EdgeS005G005082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (37592028213916559464457691185397615716738338492812693035426621497997690919637705797130432976080659079085854162452151693695331996112180501742991397975561547 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (37592028213916559464457691185397615716738338492812693035426621497997690919637705797130432976080659079085854162452151693695331996112180501742991397975561547 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G005082E0AtanShifted.lo) = q11EdgeS005G005082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G005082E0AtanValue_exact : atanI q11EdgeS005G005082E0AtanArgument = q11EdgeS005G005082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G005082E0AtanArgument q11EdgeS005G005082E0AtanMagnitude q11EdgeS005G005082E0AtanPositive q11EdgeS005G005082E0AtanValue
    q11EdgeS005G005082E0AtanMagnitude_exact q11EdgeS005G005082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082E0AtanArgument = N3.frac (457792355160111760601) (404981560470000000000) := by simp only [q11EdgeS005G005082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 404981560470000000000 ≤ (457792355160111760601 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G005082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082E0AtanPositive.lo = N3.frac (37592028213876127751780341538921802113709193010626954118179419369724069662684260008431884348248976533078812239503826638284562367690443023858885940371712693) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_abada126656d3583
  have hBridge10 : q11EdgeS005G005082E0AtanPositive.hi = N3.frac (37592028213916559464457691185397615716738338492812693035426621497997690919637705797130432976080659079085854162452151693695331996112180501742991397975561547) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a702cac39372215b
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (930772168783 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) ≤ (37592028213876127751780341538921802113709193010626954118179419369724069662684260008431884348248976533078812239503826638284562367690443023858885940371712693 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 36358305279135641090191428674581648041927638388517603482347868460830707679558019908821023232065512062816664168625515835250624182464213220022297585430560768 rfl
  have hInt13 : (37592028213876127751780341538921802113709193010626954118179419369724069662684260008431884348248976533078812239503826638284562367690443023858885940371712693 : Int) * 1099511627776 < ((930772168783 : Int)+1) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8048772541903329700816452898653980552310337810701474785582532502293067186256880069787206856098387419991153466132323771162225929244970779977702414569439231 rfl
  have hBridge14 : (rdn q11EdgeS005G005082E0AtanPositive.lo) = N3.frac (930772168783) 1099511627776 := root129_rdn_cert (930772168783 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((930772168785 : Int)-1) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) < (37592028213916559464457691185397615716738338492812693035426621497997690919637705797130432976080659079085854162452151693695331996112180501742991397975561547 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 36406365677740915181303503581885252936047869465121498254238328452705270597856466286117286648992286439594897341328386695765022201252621187675507609642729471 rfl
  have hInt17 : (37592028213916559464457691185397615716738338492812693035426621497997690919637705797130432976080659079085854162452151693695331996112180501742991397975561547 : Int) * 1099511627776 ≤ (930772168785 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8000712143298055609704377991350375658190106734097580013692072510418504267958433692490943439171613043212920293429452910647827910456562812324492390357270528 rfl
  have hBridge18 : (rup q11EdgeS005G005082E0AtanPositive.hi) = N3.frac (930772168785) 1099511627776 := root129_rup_cert (930772168785 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G005082E0AtanValue.lo = N3.frac (930772168783) (1099511627776) := by simp only [q11EdgeS005G005082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G005082E0AtanValue.hi = N3.frac (930772168785) (1099511627776) := by simp only [q11EdgeS005G005082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (930772168783 : Int) * 1099511627776 = (930772168783 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G005082E0AtanPositive.lo) = q11EdgeS005G005082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (930772168785 : Int) * 1099511627776 = (930772168785 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G005082E0AtanPositive.hi) = q11EdgeS005G005082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G005082E0 : EV := ⟨⟨((407253420347 : Rat) / 1099511627776), ((407253420421 : Rat) / 1099511627776)⟩, ⟨((1186292046165 : Rat) / 2199023255552), ((1186292046275 : Rat) / 2199023255552)⟩, ⟨((930772168783 : Rat) / 1099511627776), ((930772168785 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G005082E0AtU_exact : edge q11EdgeS005G005082E0U q11EdgeS005G005082Y = q11EdgeS005G005082E0 := by
  refine q11Edge082_exact q11EdgeS005G005082E0U q11EdgeS005G005082Y q11EdgeS005G005082E0LogArgument q11EdgeS005G005082E0AtanArgument q11EdgeS005G005082E0LogValue q11EdgeS005G005082E0AtanValue q11EdgeS005G005082E0
    q11EdgeS005G005082E0LogArgument_exact q11EdgeS005G005082E0AtanArgument_exact q11EdgeS005G005082E0LogValue_exact q11EdgeS005G005082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082E0U = N3.frac (457792355160111760601) (356375797868763245000) := by simp only [q11EdgeS005G005082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082Y = N3.frac (80996312094000000) (71275159573752649) := by simp only [q11EdgeS005G005082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (356375797868763245000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 356375797868763245000 ≤ (457792355160111760601 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G005082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (71275159573752649 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 71275159573752649 ≤ (80996312094000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G005082E0LogValue.lo = N3.frac (1186292046165) (1099511627776) := by simp only [q11EdgeS005G005082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G005082E0LogValue.hi = N3.frac (1186292046275) (1099511627776) := by simp only [q11EdgeS005G005082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1186292046165 : Int) * (2199023255552 : Int) = (1186292046165 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082E0LogValue.lo) = N3.frac (1186292046165) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1186292046275 : Int) * (2199023255552 : Int) = (1186292046275 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082E0LogValue.hi) = N3.frac (1186292046275) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G005082E0AtanValue.lo = N3.frac (930772168783) (1099511627776) := by simp only [q11EdgeS005G005082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G005082E0AtanValue.hi = N3.frac (930772168785) (1099511627776) := by simp only [q11EdgeS005G005082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1186292046165 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1012731209387 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082E0LogValue.lo) - (1 : Rat)) = N3.frac (-1012731209387) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (457792355160111760601 : Int) * (-1012731209387 : Int) * (783678667229309254267819786240000 : Int) = (-463620605489423013335532547961587 : Int) * 356375797868763245000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082E0LogValue.lo) - (1 : Rat))) = N3.frac (-463620605489423013335532547961587) (783678667229309254267819786240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (80996312094000000 : Int) * (930772168783 : Int) * (612248958772897854896734208 : Int) = (588977445868414938762515625 : Int) * 71275159573752649 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G005082Y * q11EdgeS005G005082E0AtanValue.lo) = N3.frac (588977445868414938762515625) (612248958772897854896734208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-463620605489423013335532547961587 : Int) * 612248958772897854896734208 + (588977445868414938762515625 : Int) * 783678667229309254267819786240000) * (783678667229309254267819786240000 : Int) = (290270525222148108280487452038413 : Int) * 783678667229309254267819786240000 * 612248958772897854896734208 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082E0AtanValue.lo)) = N3.frac (290270525222148108280487452038413) (783678667229309254267819786240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1186292046275 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1012731209277 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082E0LogValue.hi) - (1 : Rat)) = N3.frac (-1012731209277) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (457792355160111760601 : Int) * (-1012731209277 : Int) * (783678667229309254267819786240000 : Int) = (-463620605439065854267920254295477 : Int) * 356375797868763245000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082E0LogValue.hi) - (1 : Rat))) = N3.frac (-463620605439065854267920254295477) (783678667229309254267819786240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (80996312094000000 : Int) * (930772168785 : Int) * (612248958772897854896734208 : Int) = (588977445869680506138984375 : Int) * 71275159573752649 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G005082Y * q11EdgeS005G005082E0AtanValue.hi) = N3.frac (588977445869680506138984375) (612248958772897854896734208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (21180504519711060926157291520000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-463620605439065854267920254295477 : Int) * 612248958772897854896734208 + (588977445869680506138984375 : Int) * 783678667229309254267819786240000) * (21180504519711060926157291520000 : Int) = (7845149331733113340269722856879 : Int) * 783678667229309254267819786240000 * 612248958772897854896734208 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082E0AtanValue.hi)) = N3.frac (7845149331733113340269722856879) (21180504519711060926157291520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (783678667229309254267819786240000 : Nat) := by decide +kernel
  have hInt79 : (407253420347 : Int) * 783678667229309254267819786240000 ≤ (290270525222148108280487452038413 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (290270525222148108280487452038413 : Int) * 1099511627776 < ((407253420347 : Int)+1) * 783678667229309254267819786240000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082E0AtanValue.lo))) = N3.frac (407253420347) 1099511627776 := root129_rdn_cert (407253420347 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21180504519711060926157291520000 : Nat) := by decide +kernel
  have hInt83 : ((407253420421 : Int)-1) * 21180504519711060926157291520000 < (7845149331733113340269722856879 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (7845149331733113340269722856879 : Int) * 1099511627776 ≤ (407253420421 : Int) * 21180504519711060926157291520000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082E0AtanValue.hi))) = N3.frac (407253420421) 1099511627776 := root129_rup_cert (407253420421 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G005082E0.g.lo = N3.frac (407253420347) (1099511627776) := by simp only [q11EdgeS005G005082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (407253420347 : Int) * 1099511627776 = (407253420347 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082E0AtanValue.lo))) = q11EdgeS005G005082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G005082E0.g.hi = N3.frac (407253420421) (1099511627776) := by simp only [q11EdgeS005G005082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (407253420421 : Int) * 1099511627776 = (407253420421 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082E0AtanValue.hi))) = q11EdgeS005G005082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G005082E0.l.lo = N3.frac (1186292046165) (2199023255552) := by simp only [q11EdgeS005G005082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1186292046165 : Int) * 2199023255552 = (1186292046165 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082E0LogValue.lo) = q11EdgeS005G005082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G005082E0.l.hi = N3.frac (1186292046275) (2199023255552) := by simp only [q11EdgeS005G005082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1186292046275 : Int) * 2199023255552 = (1186292046275 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082E0LogValue.hi) = q11EdgeS005G005082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G005082E0.a.lo = N3.frac (930772168783) (1099511627776) := by simp only [q11EdgeS005G005082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (930772168783 : Int) * 1099511627776 = (930772168783 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G005082E0AtanValue.lo = q11EdgeS005G005082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G005082E0.a.hi = N3.frac (930772168785) (1099511627776) := by simp only [q11EdgeS005G005082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (930772168785 : Int) * 1099511627776 = (930772168785 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G005082E0AtanValue.hi = q11EdgeS005G005082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G005082E0_exact : edge (q11EdgeS005G005082X) q11EdgeS005G005082Y = q11EdgeS005G005082E0 := by
  rw [q11EdgeS005G005082E0U_exact]
  exact q11EdgeS005G005082E0AtU_exact

end Li2Lean.P0.Q11Data
end
