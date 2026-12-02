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

def q11EdgeS005G005082F03U : Rat := ((1705107647700783118101 : Rat) / 356375797868763245000)
def q11EdgeS005G005082F03LogArgument : Rat := ((3071402154568414183237035415309360113846201 : Rat) / 127003709306597597437112105862930025000000)
def q11EdgeS005G005082F03AtanArgument : Rat := ((568369215900261039367 : Rat) / 134993853490000000000)
theorem q11EdgeS005G005082F03U_exact : q11EdgeS005G005082X + frequencyEdge 3 = q11EdgeS005G005082F03U := by
  have hBridge1 : q11EdgeS005G005082X = N3.frac (457792355160111760601) (356375797868763245000) := by simp only [q11EdgeS005G005082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((457792355160111760601 : Int) * 2 + (7 : Int) * 356375797868763245000) * (356375797868763245000 : Int) = (1705107647700783118101 : Int) * 356375797868763245000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G005082X + frequencyEdge 3) = N3.frac (1705107647700783118101) (356375797868763245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G005082F03U = N3.frac (1705107647700783118101) (356375797868763245000) := by simp only [q11EdgeS005G005082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1705107647700783118101 : Int) * 356375797868763245000 = (1705107647700783118101 : Int) * 356375797868763245000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G005082X + frequencyEdge 3) = q11EdgeS005G005082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G005082F03LogArgument_exact : q11EdgeS005G005082F03U ^ 2 + q11EdgeS005G005082Y ^ 2 = q11EdgeS005G005082F03LogArgument := by
  have hBridge1 : q11EdgeS005G005082F03U = N3.frac (1705107647700783118101) (356375797868763245000) := by simp only [q11EdgeS005G005082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1705107647700783118101 : Int) * (1705107647700783118101 : Int) * (127003709306597597437112105862930025000000 : Int) = (2907392090247697916616135415309360113846201 : Int) * 356375797868763245000 * 356375797868763245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F03U * q11EdgeS005G005082F03U) = N3.frac (2907392090247697916616135415309360113846201) (127003709306597597437112105862930025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F03U ^ 2) = (q11EdgeS005G005082F03U * q11EdgeS005G005082F03U) := pow_two q11EdgeS005G005082F03U
  have hBridge8 : (q11EdgeS005G005082F03U ^ 2) = N3.frac (2907392090247697916616135415309360113846201) (127003709306597597437112105862930025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2907392090247697916616135415309360113846201 : Int) * 5080148372263903897484484234517201 + (6560402572828650664836000000000000 : Int) * 127003709306597597437112105862930025000000) * (127003709306597597437112105862930025000000 : Int) = (3071402154568414183237035415309360113846201 : Int) * 127003709306597597437112105862930025000000 * 5080148372263903897484484234517201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G005082F03U ^ 2) + (q11EdgeS005G005082Y ^ 2)) = N3.frac (3071402154568414183237035415309360113846201) (127003709306597597437112105862930025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G005082F03LogArgument = N3.frac (3071402154568414183237035415309360113846201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3071402154568414183237035415309360113846201 : Int) * 127003709306597597437112105862930025000000 = (3071402154568414183237035415309360113846201 : Int) * 127003709306597597437112105862930025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G005082F03U ^ 2) + (q11EdgeS005G005082Y ^ 2)) = q11EdgeS005G005082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G005082F03AtanArgument_exact : q11EdgeS005G005082F03U / q11EdgeS005G005082Y = q11EdgeS005G005082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G005082F03U = N3.frac (1705107647700783118101) (356375797868763245000) := by simp only [q11EdgeS005G005082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082Y = N3.frac (80996312094000000) (71275159573752649) := by simp only [q11EdgeS005G005082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (134993853490000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (80996312094000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1705107647700783118101 : Int) * 71275159573752649 * (134993853490000000000 : Int) = (568369215900261039367 : Int) * 356375797868763245000 * (80996312094000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F03U / q11EdgeS005G005082Y) = N3.frac (568369215900261039367) (134993853490000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G005082F03AtanArgument = N3.frac (568369215900261039367) (134993853490000000000) := by simp only [q11EdgeS005G005082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (134993853490000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (134993853490000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (568369215900261039367 : Int) * 134993853490000000000 = (568369215900261039367 : Int) * 134993853490000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G005082F03U / q11EdgeS005G005082Y) = q11EdgeS005G005082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G005082F03LogK : Int := 5
def q11EdgeS005G005082F03LogDown : Rat := ((415470441887 : Rat) / 549755813888)
def q11EdgeS005G005082F03LogUp : Rat := ((830940883775 : Rat) / 1099511627776)
def q11EdgeS005G005082F03LogY : Rat := ((-134285372001 : Rat) / 965226255775)
theorem q11EdgeS005G005082F03LogK_exact : logRed q11EdgeS005G005082F03LogArgument = q11EdgeS005G005082F03LogK := by
  have hBridge1 : q11EdgeS005G005082F03LogArgument = N3.frac (3071402154568414183237035415309360113846201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (127003709306597597437112105862930025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (17038782796157259121076229431698887593801 : Int) * 3071402154568414183237035415309360113846201 + (-412058470394785851230438693441799176864411 : Int) * 127003709306597597437112105862930025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G005082F03LogArgument.num = (3071402154568414183237035415309360113846201 : Int) ∧ q11EdgeS005G005082F03LogArgument.den = (127003709306597597437112105862930025000000 : Nat) := N3.canonical hInt2 (17038782796157259121076229431698887593801) (-412058470394785851230438693441799176864411) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3071402154568414183237035415309360113846201 := by decide +kernel
  have hInt6 : (3071402154568414183237035415309360113846201 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 3071402154568414183237035415309360113846201 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 127003709306597597437112105862930025000000 := by decide +kernel
  have hInt9 : (127003709306597597437112105862930025000000 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 127003709306597597437112105862930025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4064118697811123117987587387613760800000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3071402154568414183237035415309360113846201 : Int) * 1 * (4064118697811123117987587387613760800000000 : Int) = (3071402154568414183237035415309360113846201 : Int) * 127003709306597597437112105862930025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082F03LogArgument / pow2z (5 : Int)) = N3.frac (3071402154568414183237035415309360113846201) (4064118697811123117987587387613760800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4064118697811123117987587387613760800000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (3071402154568414183237035415309360113846201 : Int) * 3 ≤ (4 : Int) * 4064118697811123117987587387613760800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G005082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (4064118697811123117987587387613760800000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 4064118697811123117987587387613760800000000 ≤ (3071402154568414183237035415309360113846201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G005082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 136 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G005082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G005082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3071402154568414183237035415309360113846201 : Int) - (Nat.log2 127003709306597597437112105862930025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G005082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS005G005082F03LogDown_exact : rdn (q11EdgeS005G005082F03LogArgument / pow2z q11EdgeS005G005082F03LogK) = q11EdgeS005G005082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G005082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G005082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G005082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F03LogArgument = N3.frac (3071402154568414183237035415309360113846201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4064118697811123117987587387613760800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3071402154568414183237035415309360113846201 : Int) * 1 * (4064118697811123117987587387613760800000000 : Int) = (3071402154568414183237035415309360113846201 : Int) * 127003709306597597437112105862930025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F03LogArgument / pow2z q11EdgeS005G005082F03LogK) = N3.frac (3071402154568414183237035415309360113846201) (4064118697811123117987587387613760800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4064118697811123117987587387613760800000000 : Nat) := by decide +kernel
  have hInt17 : (830940883774 : Int) * 4064118697811123117987587387613760800000000 ≤ (3071402154568414183237035415309360113846201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3071402154568414183237035415309360113846201 : Int) * 1099511627776 < ((830940883774 : Int)+1) * 4064118697811123117987587387613760800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G005082F03LogArgument / pow2z q11EdgeS005G005082F03LogK)) = N3.frac (830940883774) 1099511627776 := root129_rdn_cert (830940883774 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G005082F03LogDown = N3.frac (415470441887) (549755813888) := by simp only [q11EdgeS005G005082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (830940883774 : Int) * 549755813888 = (415470441887 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G005082F03LogArgument / pow2z q11EdgeS005G005082F03LogK)) = q11EdgeS005G005082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G005082F03LogUp_exact : rup (q11EdgeS005G005082F03LogArgument / pow2z q11EdgeS005G005082F03LogK) = q11EdgeS005G005082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G005082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G005082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G005082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F03LogArgument = N3.frac (3071402154568414183237035415309360113846201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4064118697811123117987587387613760800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3071402154568414183237035415309360113846201 : Int) * 1 * (4064118697811123117987587387613760800000000 : Int) = (3071402154568414183237035415309360113846201 : Int) * 127003709306597597437112105862930025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F03LogArgument / pow2z q11EdgeS005G005082F03LogK) = N3.frac (3071402154568414183237035415309360113846201) (4064118697811123117987587387613760800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4064118697811123117987587387613760800000000 : Nat) := by decide +kernel
  have hInt17 : ((830940883775 : Int)-1) * 4064118697811123117987587387613760800000000 < (3071402154568414183237035415309360113846201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3071402154568414183237035415309360113846201 : Int) * 1099511627776 ≤ (830940883775 : Int) * 4064118697811123117987587387613760800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G005082F03LogArgument / pow2z q11EdgeS005G005082F03LogK)) = N3.frac (830940883775) 1099511627776 := root129_rup_cert (830940883775 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G005082F03LogUp = N3.frac (830940883775) (1099511627776) := by simp only [q11EdgeS005G005082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (830940883775 : Int) * 1099511627776 = (830940883775 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G005082F03LogArgument / pow2z q11EdgeS005G005082F03LogK)) = q11EdgeS005G005082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G005082F03LogY_exact : logCoordinate q11EdgeS005G005082F03LogDown = q11EdgeS005G005082F03LogY := by
  have hBridge1 : q11EdgeS005G005082F03LogDown = N3.frac (415470441887) (549755813888) := by simp only [q11EdgeS005G005082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((415470441887 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-134285372001 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G005082F03LogDown - (1 : Rat)) = N3.frac (-134285372001) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((415470441887 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (965226255775 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G005082F03LogDown + (1 : Rat)) = N3.frac (965226255775) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (965226255775 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (965226255775 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-134285372001 : Int) * 549755813888 * (965226255775 : Int) = (-134285372001 : Int) * 549755813888 * (965226255775 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G005082F03LogDown - (1 : Rat)) / (q11EdgeS005G005082F03LogDown + (1 : Rat))) = N3.frac (-134285372001) (965226255775) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G005082F03LogDown = ((q11EdgeS005G005082F03LogDown - (1 : Rat)) / (q11EdgeS005G005082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G005082F03LogDown = N3.frac (-134285372001) (965226255775) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G005082F03LogY = N3.frac (-134285372001) (965226255775) := by simp only [q11EdgeS005G005082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (965226255775 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (965226255775 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-134285372001 : Int) * 965226255775 = (-134285372001 : Int) * 965226255775 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G005082F03LogDown = q11EdgeS005G005082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G005082F03LogH0 : Rat := ((4945555212771095117183713719407389205087921881605643491560848607330544993465221585342555509091983154308741269821725693012 : Rat) / 4913481320944911708248189465001506764474572326792835989954379576948696945243732883608126537241699677787743282318115234375)
def q11EdgeS005G005082F03LogH1 : Rat := ((5335996077677363726350059838871805777155253589159562983827431133842729198464654444323961355591911 : Rat) / 15821669571546401834075909344106019446356675165233132515439173450279681713081093663919219970703125)
def q11EdgeS005G005082F03LogH2 : Rat := ((1148038448072222930236935122403788721798991054515382924956000315103524512 : Rat) / 5660734702933539325635859268988179827558801196543595228393724161865234375)
def q11EdgeS005G005082F03LogH3 : Rat := ((881267356750525897908259117627972367730102549637 : Rat) / 6075954986689330108243877341280322348114940234375)
def q11EdgeS005G005082F03LogH4 : Rat := ((946415638492064138368444 : Rat) / 8384955523536831487655625)
def q11EdgeS005G005082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G005082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G005082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G005082F03LogP1 : Rat := ((18032561133446954744001 : Rat) / 931661724837425720850625)
def q11EdgeS005G005082F03LogP2 : Rat := ((325173261031501721178964563569450999445488001 : Rat) / 867993569527047158320553905897188906873562890625)
def q11EdgeS005G005082F03LogP3 : Rat := ((5863706708512859157594704527192924825165146141291736815441472232001 : Rat) / 808676386133362760805122752712597118222685885220513604056246308837890625)
def q11EdgeS005G005082F03LogP4 : Rat := ((105737649689861155806745701915877587471728584072092425288323887610882301622385557034976001 : Rat) / 753412836740304849241709968766953306969365484058720595973293973822841986337194936377105712890625)
def q11EdgeS005G005082F03LogP5 : Rat := ((1906720632139419726515579113521895819257218723809216672356831930520610441874907633152837960835856616130133720001 : Rat) / 701925902992130244035455637857358109210653189541833712850625653849813849320533269086875219605957096826820468902587890625)
def q11EdgeS005G005082F03LogP6 : Rat := ((34383056363458708629557620678286993389235356752046244633788815338676905218416637092259334892856991720081175347226723365257944768464001 : Rat) / 653957497489715626887523861869553854005994253590628687605413287602575550556258835516051062098273424845410459272900524211012373030185699462890625)
theorem q11EdgeS005G005082F03LogH6_exact : hsum (q11EdgeS005G005082F03LogY ^ 2) 6 0 = q11EdgeS005G005082F03LogH6 := by
  have hBridge1 : q11EdgeS005G005082F03LogY = N3.frac (-134285372001) (965226255775) := by simp only [q11EdgeS005G005082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (965226255775 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (965226255775 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-134285372001 : Int) * (-134285372001 : Int) * (931661724837425720850625 : Int) = (18032561133446954744001 : Int) * 965226255775 * 965226255775 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogY) = N3.frac (18032561133446954744001) (931661724837425720850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F03LogY ^ 2) = (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogY) := pow_two q11EdgeS005G005082F03LogY
  have hBridge8 : (q11EdgeS005G005082F03LogY ^ 2) = N3.frac (18032561133446954744001) (931661724837425720850625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G005082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G005082F03LogH5_exact : hsum (q11EdgeS005G005082F03LogY ^ 2) 5 1 = q11EdgeS005G005082F03LogH5 := by
  have hBridge1 : q11EdgeS005G005082F03LogY = N3.frac (-134285372001) (965226255775) := by simp only [q11EdgeS005G005082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (965226255775 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (965226255775 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-134285372001 : Int) * (-134285372001 : Int) * (931661724837425720850625 : Int) = (18032561133446954744001 : Int) * 965226255775 * 965226255775 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogY) = N3.frac (18032561133446954744001) (931661724837425720850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F03LogY ^ 2) = (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogY) := pow_two q11EdgeS005G005082F03LogY
  have hBridge8 : (q11EdgeS005G005082F03LogY ^ 2) = N3.frac (18032561133446954744001) (931661724837425720850625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18032561133446954744001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 931661724837425720850625 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082F03LogY ^ 2) * q11EdgeS005G005082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G005082F03LogY ^ 2) * q11EdgeS005G005082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G005082F03LogY ^ 2) * q11EdgeS005G005082F03LogH6)) = q11EdgeS005G005082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082F03LogY ^ 2) 5 0 q11EdgeS005G005082F03LogH6 q11EdgeS005G005082F03LogH5 q11EdgeS005G005082F03LogH6_exact hBridge32
theorem q11EdgeS005G005082F03LogH4_exact : hsum (q11EdgeS005G005082F03LogY ^ 2) 4 2 = q11EdgeS005G005082F03LogH4 := by
  have hBridge1 : q11EdgeS005G005082F03LogY = N3.frac (-134285372001) (965226255775) := by simp only [q11EdgeS005G005082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (965226255775 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (965226255775 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-134285372001 : Int) * (-134285372001 : Int) * (931661724837425720850625 : Int) = (18032561133446954744001 : Int) * 965226255775 * 965226255775 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogY) = N3.frac (18032561133446954744001) (931661724837425720850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F03LogY ^ 2) = (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogY) := pow_two q11EdgeS005G005082F03LogY
  have hBridge8 : (q11EdgeS005G005082F03LogY ^ 2) = N3.frac (18032561133446954744001) (931661724837425720850625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F03LogH4 = N3.frac (946415638492064138368444) (8384955523536831487655625) := by simp only [q11EdgeS005G005082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18032561133446954744001 : Int) * (1 : Int) * (931661724837425720850625 : Int) = (1639323739404268613091 : Int) * 931661724837425720850625 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082F03LogY ^ 2) * q11EdgeS005G005082F03LogH5) = N3.frac (1639323739404268613091) (931661724837425720850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8384955523536831487655625 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 931661724837425720850625 + (1639323739404268613091 : Int) * 9) * (8384955523536831487655625 : Int) = (946415638492064138368444 : Int) * 9 * 931661724837425720850625 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G005082F03LogY ^ 2) * q11EdgeS005G005082F03LogH5)) = N3.frac (946415638492064138368444) (8384955523536831487655625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8384955523536831487655625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8384955523536831487655625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (946415638492064138368444 : Int) * 8384955523536831487655625 = (946415638492064138368444 : Int) * 8384955523536831487655625 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G005082F03LogY ^ 2) * q11EdgeS005G005082F03LogH5)) = q11EdgeS005G005082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082F03LogY ^ 2) 4 1 q11EdgeS005G005082F03LogH5 q11EdgeS005G005082F03LogH4 q11EdgeS005G005082F03LogH5_exact hBridge32
theorem q11EdgeS005G005082F03LogH3_exact : hsum (q11EdgeS005G005082F03LogY ^ 2) 3 3 = q11EdgeS005G005082F03LogH3 := by
  have hBridge1 : q11EdgeS005G005082F03LogY = N3.frac (-134285372001) (965226255775) := by simp only [q11EdgeS005G005082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (965226255775 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (965226255775 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-134285372001 : Int) * (-134285372001 : Int) * (931661724837425720850625 : Int) = (18032561133446954744001 : Int) * 965226255775 * 965226255775 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogY) = N3.frac (18032561133446954744001) (931661724837425720850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F03LogY ^ 2) = (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogY) := pow_two q11EdgeS005G005082F03LogY
  have hBridge8 : (q11EdgeS005G005082F03LogY ^ 2) = N3.frac (18032561133446954744001) (931661724837425720850625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F03LogH3 = N3.frac (881267356750525897908259117627972367730102549637) (6075954986689330108243877341280322348114940234375) := by simp only [q11EdgeS005G005082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082F03LogH4 = N3.frac (946415638492064138368444) (8384955523536831487655625) := by simp only [q11EdgeS005G005082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8384955523536831487655625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (867993569527047158320553905897188906873562890625 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18032561133446954744001 : Int) * (946415638492064138368444 : Int) * (867993569527047158320553905897188906873562890625 : Int) = (1896255317639819941100744532969065836648522716 : Int) * 931661724837425720850625 * 8384955523536831487655625 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082F03LogY ^ 2) * q11EdgeS005G005082F03LogH4) = N3.frac (1896255317639819941100744532969065836648522716) (867993569527047158320553905897188906873562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (867993569527047158320553905897188906873562890625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6075954986689330108243877341280322348114940234375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 867993569527047158320553905897188906873562890625 + (1896255317639819941100744532969065836648522716 : Int) * 7) * (6075954986689330108243877341280322348114940234375 : Int) = (881267356750525897908259117627972367730102549637 : Int) * 7 * 867993569527047158320553905897188906873562890625 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G005082F03LogY ^ 2) * q11EdgeS005G005082F03LogH4)) = N3.frac (881267356750525897908259117627972367730102549637) (6075954986689330108243877341280322348114940234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6075954986689330108243877341280322348114940234375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6075954986689330108243877341280322348114940234375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (881267356750525897908259117627972367730102549637 : Int) * 6075954986689330108243877341280322348114940234375 = (881267356750525897908259117627972367730102549637 : Int) * 6075954986689330108243877341280322348114940234375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G005082F03LogY ^ 2) * q11EdgeS005G005082F03LogH4)) = q11EdgeS005G005082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082F03LogY ^ 2) 3 2 q11EdgeS005G005082F03LogH4 q11EdgeS005G005082F03LogH3 q11EdgeS005G005082F03LogH4_exact hBridge32
theorem q11EdgeS005G005082F03LogH2_exact : hsum (q11EdgeS005G005082F03LogY ^ 2) 2 4 = q11EdgeS005G005082F03LogH2 := by
  have hBridge1 : q11EdgeS005G005082F03LogY = N3.frac (-134285372001) (965226255775) := by simp only [q11EdgeS005G005082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (965226255775 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (965226255775 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-134285372001 : Int) * (-134285372001 : Int) * (931661724837425720850625 : Int) = (18032561133446954744001 : Int) * 965226255775 * 965226255775 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogY) = N3.frac (18032561133446954744001) (931661724837425720850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F03LogY ^ 2) = (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogY) := pow_two q11EdgeS005G005082F03LogY
  have hBridge8 : (q11EdgeS005G005082F03LogY ^ 2) = N3.frac (18032561133446954744001) (931661724837425720850625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F03LogH2 = N3.frac (1148038448072222930236935122403788721798991054515382924956000315103524512) (5660734702933539325635859268988179827558801196543595228393724161865234375) := by simp only [q11EdgeS005G005082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082F03LogH3 = N3.frac (881267356750525897908259117627972367730102549637) (6075954986689330108243877341280322348114940234375) := by simp only [q11EdgeS005G005082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6075954986689330108243877341280322348114940234375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5660734702933539325635859268988179827558801196543595228393724161865234375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18032561133446954744001 : Int) * (881267356750525897908259117627972367730102549637 : Int) * (5660734702933539325635859268988179827558801196543595228393724161865234375 : Int) = (15891507485515065109763268606152756287230815206663879277255482730477637 : Int) * 931661724837425720850625 * 6075954986689330108243877341280322348114940234375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082F03LogY ^ 2) * q11EdgeS005G005082F03LogH3) = N3.frac (15891507485515065109763268606152756287230815206663879277255482730477637) (5660734702933539325635859268988179827558801196543595228393724161865234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5660734702933539325635859268988179827558801196543595228393724161865234375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5660734702933539325635859268988179827558801196543595228393724161865234375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5660734702933539325635859268988179827558801196543595228393724161865234375 + (15891507485515065109763268606152756287230815206663879277255482730477637 : Int) * 5) * (5660734702933539325635859268988179827558801196543595228393724161865234375 : Int) = (1148038448072222930236935122403788721798991054515382924956000315103524512 : Int) * 5 * 5660734702933539325635859268988179827558801196543595228393724161865234375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G005082F03LogY ^ 2) * q11EdgeS005G005082F03LogH3)) = N3.frac (1148038448072222930236935122403788721798991054515382924956000315103524512) (5660734702933539325635859268988179827558801196543595228393724161865234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5660734702933539325635859268988179827558801196543595228393724161865234375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5660734702933539325635859268988179827558801196543595228393724161865234375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1148038448072222930236935122403788721798991054515382924956000315103524512 : Int) * 5660734702933539325635859268988179827558801196543595228393724161865234375 = (1148038448072222930236935122403788721798991054515382924956000315103524512 : Int) * 5660734702933539325635859268988179827558801196543595228393724161865234375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G005082F03LogY ^ 2) * q11EdgeS005G005082F03LogH3)) = q11EdgeS005G005082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082F03LogY ^ 2) 2 3 q11EdgeS005G005082F03LogH3 q11EdgeS005G005082F03LogH2 q11EdgeS005G005082F03LogH3_exact hBridge32
theorem q11EdgeS005G005082F03LogH1_exact : hsum (q11EdgeS005G005082F03LogY ^ 2) 1 5 = q11EdgeS005G005082F03LogH1 := by
  have hBridge1 : q11EdgeS005G005082F03LogY = N3.frac (-134285372001) (965226255775) := by simp only [q11EdgeS005G005082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (965226255775 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (965226255775 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-134285372001 : Int) * (-134285372001 : Int) * (931661724837425720850625 : Int) = (18032561133446954744001 : Int) * 965226255775 * 965226255775 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogY) = N3.frac (18032561133446954744001) (931661724837425720850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F03LogY ^ 2) = (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogY) := pow_two q11EdgeS005G005082F03LogY
  have hBridge8 : (q11EdgeS005G005082F03LogY ^ 2) = N3.frac (18032561133446954744001) (931661724837425720850625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F03LogH1 = N3.frac (5335996077677363726350059838871805777155253589159562983827431133842729198464654444323961355591911) (15821669571546401834075909344106019446356675165233132515439173450279681713081093663919219970703125) := by simp only [q11EdgeS005G005082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082F03LogH2 = N3.frac (1148038448072222930236935122403788721798991054515382924956000315103524512) (5660734702933539325635859268988179827558801196543595228393724161865234375) := by simp only [q11EdgeS005G005082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5660734702933539325635859268988179827558801196543595228393724161865234375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5273889857182133944691969781368673148785558388411044171813057816759893904360364554639739990234375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18032561133446954744001 : Int) * (1148038448072222930236935122403788721798991054515382924956000315103524512 : Int) * (5273889857182133944691969781368673148785558388411044171813057816759893904360364554639739990234375 : Int) = (20702073498409927219363352501044209456565066916172937338124439027611764701429963228073788452512 : Int) * 931661724837425720850625 * 5660734702933539325635859268988179827558801196543595228393724161865234375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082F03LogY ^ 2) * q11EdgeS005G005082F03LogH2) = N3.frac (20702073498409927219363352501044209456565066916172937338124439027611764701429963228073788452512) (5273889857182133944691969781368673148785558388411044171813057816759893904360364554639739990234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5273889857182133944691969781368673148785558388411044171813057816759893904360364554639739990234375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (15821669571546401834075909344106019446356675165233132515439173450279681713081093663919219970703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5273889857182133944691969781368673148785558388411044171813057816759893904360364554639739990234375 + (20702073498409927219363352501044209456565066916172937338124439027611764701429963228073788452512 : Int) * 3) * (15821669571546401834075909344106019446356675165233132515439173450279681713081093663919219970703125 : Int) = (5335996077677363726350059838871805777155253589159562983827431133842729198464654444323961355591911 : Int) * 3 * 5273889857182133944691969781368673148785558388411044171813057816759893904360364554639739990234375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G005082F03LogY ^ 2) * q11EdgeS005G005082F03LogH2)) = N3.frac (5335996077677363726350059838871805777155253589159562983827431133842729198464654444323961355591911) (15821669571546401834075909344106019446356675165233132515439173450279681713081093663919219970703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15821669571546401834075909344106019446356675165233132515439173450279681713081093663919219970703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15821669571546401834075909344106019446356675165233132515439173450279681713081093663919219970703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5335996077677363726350059838871805777155253589159562983827431133842729198464654444323961355591911 : Int) * 15821669571546401834075909344106019446356675165233132515439173450279681713081093663919219970703125 = (5335996077677363726350059838871805777155253589159562983827431133842729198464654444323961355591911 : Int) * 15821669571546401834075909344106019446356675165233132515439173450279681713081093663919219970703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G005082F03LogY ^ 2) * q11EdgeS005G005082F03LogH2)) = q11EdgeS005G005082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082F03LogY ^ 2) 1 4 q11EdgeS005G005082F03LogH2 q11EdgeS005G005082F03LogH1 q11EdgeS005G005082F03LogH2_exact hBridge32
theorem q11EdgeS005G005082F03LogH0_exact : hsum (q11EdgeS005G005082F03LogY ^ 2) 0 6 = q11EdgeS005G005082F03LogH0 := by
  have hBridge1 : q11EdgeS005G005082F03LogY = N3.frac (-134285372001) (965226255775) := by simp only [q11EdgeS005G005082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (965226255775 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (965226255775 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-134285372001 : Int) * (-134285372001 : Int) * (931661724837425720850625 : Int) = (18032561133446954744001 : Int) * 965226255775 * 965226255775 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogY) = N3.frac (18032561133446954744001) (931661724837425720850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F03LogY ^ 2) = (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogY) := pow_two q11EdgeS005G005082F03LogY
  have hBridge8 : (q11EdgeS005G005082F03LogY ^ 2) = N3.frac (18032561133446954744001) (931661724837425720850625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F03LogH0 = N3.frac (4945555212771095117183713719407389205087921881605643491560848607330544993465221585342555509091983154308741269821725693012) (4913481320944911708248189465001506764474572326792835989954379576948696945243732883608126537241699677787743282318115234375) := by simp only [q11EdgeS005G005082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082F03LogH1 = N3.frac (5335996077677363726350059838871805777155253589159562983827431133842729198464654444323961355591911) (15821669571546401834075909344106019446356675165233132515439173450279681713081093663919219970703125) := by simp only [q11EdgeS005G005082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15821669571546401834075909344106019446356675165233132515439173450279681713081093663919219970703125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4913481320944911708248189465001506764474572326792835989954379576948696945243732883608126537241699677787743282318115234375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18032561133446954744001 : Int) * (5335996077677363726350059838871805777155253589159562983827431133842729198464654444323961355591911 : Int) * (4913481320944911708248189465001506764474572326792835989954379576948696945243732883608126537241699677787743282318115234375 : Int) = (32073891826183408935524254405882440613349554812807501606469030381848048221488701734428971850283476520997987503610458637 : Int) * 931661724837425720850625 * 15821669571546401834075909344106019446356675165233132515439173450279681713081093663919219970703125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082F03LogY ^ 2) * q11EdgeS005G005082F03LogH1) = N3.frac (32073891826183408935524254405882440613349554812807501606469030381848048221488701734428971850283476520997987503610458637) (4913481320944911708248189465001506764474572326792835989954379576948696945243732883608126537241699677787743282318115234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4913481320944911708248189465001506764474572326792835989954379576948696945243732883608126537241699677787743282318115234375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4913481320944911708248189465001506764474572326792835989954379576948696945243732883608126537241699677787743282318115234375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4913481320944911708248189465001506764474572326792835989954379576948696945243732883608126537241699677787743282318115234375 + (32073891826183408935524254405882440613349554812807501606469030381848048221488701734428971850283476520997987503610458637 : Int) * 1) * (4913481320944911708248189465001506764474572326792835989954379576948696945243732883608126537241699677787743282318115234375 : Int) = (4945555212771095117183713719407389205087921881605643491560848607330544993465221585342555509091983154308741269821725693012 : Int) * 1 * 4913481320944911708248189465001506764474572326792835989954379576948696945243732883608126537241699677787743282318115234375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G005082F03LogY ^ 2) * q11EdgeS005G005082F03LogH1)) = N3.frac (4945555212771095117183713719407389205087921881605643491560848607330544993465221585342555509091983154308741269821725693012) (4913481320944911708248189465001506764474572326792835989954379576948696945243732883608126537241699677787743282318115234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4913481320944911708248189465001506764474572326792835989954379576948696945243732883608126537241699677787743282318115234375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4913481320944911708248189465001506764474572326792835989954379576948696945243732883608126537241699677787743282318115234375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4945555212771095117183713719407389205087921881605643491560848607330544993465221585342555509091983154308741269821725693012 : Int) * 4913481320944911708248189465001506764474572326792835989954379576948696945243732883608126537241699677787743282318115234375 = (4945555212771095117183713719407389205087921881605643491560848607330544993465221585342555509091983154308741269821725693012 : Int) * 4913481320944911708248189465001506764474572326792835989954379576948696945243732883608126537241699677787743282318115234375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G005082F03LogY ^ 2) * q11EdgeS005G005082F03LogH1)) = q11EdgeS005G005082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082F03LogY ^ 2) 0 5 q11EdgeS005G005082F03LogH1 q11EdgeS005G005082F03LogH0 q11EdgeS005G005082F03LogH1_exact hBridge32
theorem q11EdgeS005G005082F03LogP0_exact : (q11EdgeS005G005082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G005082F03LogP0 := by
  have hBridge1 : q11EdgeS005G005082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G005082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G005082F03LogP1_exact : (q11EdgeS005G005082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G005082F03LogP1 := by
  have hBridge1 : q11EdgeS005G005082F03LogP1 = N3.frac (18032561133446954744001) (931661724837425720850625) := by simp only [q11EdgeS005G005082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F03LogY = N3.frac (-134285372001) (965226255775) := by simp only [q11EdgeS005G005082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (965226255775 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (965226255775 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-134285372001 : Int) * (-134285372001 : Int) * (931661724837425720850625 : Int) = (18032561133446954744001 : Int) * 965226255775 * 965226255775 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogY) = N3.frac (18032561133446954744001) (931661724837425720850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F03LogY ^ 2) = (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogY) := pow_two q11EdgeS005G005082F03LogY
  have hBridge10 : (q11EdgeS005G005082F03LogY ^ 2) = N3.frac (18032561133446954744001) (931661724837425720850625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (18032561133446954744001 : Int) * (931661724837425720850625 : Int) = (18032561133446954744001 : Int) * 1 * 931661724837425720850625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F03LogP0 * (q11EdgeS005G005082F03LogY ^ 2)) = N3.frac (18032561133446954744001) (931661724837425720850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18032561133446954744001 : Int) * 931661724837425720850625 = (18032561133446954744001 : Int) * 931661724837425720850625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082F03LogP0 * (q11EdgeS005G005082F03LogY ^ 2)) = q11EdgeS005G005082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F03LogY ^ 2) 0 q11EdgeS005G005082F03LogP0 q11EdgeS005G005082F03LogP1 q11EdgeS005G005082F03LogP0_exact hBridge19
theorem q11EdgeS005G005082F03LogP2_exact : (q11EdgeS005G005082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G005082F03LogP2 := by
  have hBridge1 : q11EdgeS005G005082F03LogP2 = N3.frac (325173261031501721178964563569450999445488001) (867993569527047158320553905897188906873562890625) := by simp only [q11EdgeS005G005082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082F03LogP1 = N3.frac (18032561133446954744001) (931661724837425720850625) := by simp only [q11EdgeS005G005082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F03LogY = N3.frac (-134285372001) (965226255775) := by simp only [q11EdgeS005G005082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (965226255775 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (965226255775 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-134285372001 : Int) * (-134285372001 : Int) * (931661724837425720850625 : Int) = (18032561133446954744001 : Int) * 965226255775 * 965226255775 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogY) = N3.frac (18032561133446954744001) (931661724837425720850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F03LogY ^ 2) = (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogY) := pow_two q11EdgeS005G005082F03LogY
  have hBridge10 : (q11EdgeS005G005082F03LogY ^ 2) = N3.frac (18032561133446954744001) (931661724837425720850625) := hBridge9.trans hBridge8
  have hInt11 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (867993569527047158320553905897188906873562890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18032561133446954744001 : Int) * (18032561133446954744001 : Int) * (867993569527047158320553905897188906873562890625 : Int) = (325173261031501721178964563569450999445488001 : Int) * 931661724837425720850625 * 931661724837425720850625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F03LogP1 * (q11EdgeS005G005082F03LogY ^ 2)) = N3.frac (325173261031501721178964563569450999445488001) (867993569527047158320553905897188906873562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (867993569527047158320553905897188906873562890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (867993569527047158320553905897188906873562890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (325173261031501721178964563569450999445488001 : Int) * 867993569527047158320553905897188906873562890625 = (325173261031501721178964563569450999445488001 : Int) * 867993569527047158320553905897188906873562890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082F03LogP1 * (q11EdgeS005G005082F03LogY ^ 2)) = q11EdgeS005G005082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F03LogY ^ 2) 1 q11EdgeS005G005082F03LogP1 q11EdgeS005G005082F03LogP2 q11EdgeS005G005082F03LogP1_exact hBridge19
theorem q11EdgeS005G005082F03LogP3_exact : (q11EdgeS005G005082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G005082F03LogP3 := by
  have hBridge1 : q11EdgeS005G005082F03LogP3 = N3.frac (5863706708512859157594704527192924825165146141291736815441472232001) (808676386133362760805122752712597118222685885220513604056246308837890625) := by simp only [q11EdgeS005G005082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082F03LogP2 = N3.frac (325173261031501721178964563569450999445488001) (867993569527047158320553905897188906873562890625) := by simp only [q11EdgeS005G005082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F03LogY = N3.frac (-134285372001) (965226255775) := by simp only [q11EdgeS005G005082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (965226255775 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (965226255775 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-134285372001 : Int) * (-134285372001 : Int) * (931661724837425720850625 : Int) = (18032561133446954744001 : Int) * 965226255775 * 965226255775 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogY) = N3.frac (18032561133446954744001) (931661724837425720850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F03LogY ^ 2) = (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogY) := pow_two q11EdgeS005G005082F03LogY
  have hBridge10 : (q11EdgeS005G005082F03LogY ^ 2) = N3.frac (18032561133446954744001) (931661724837425720850625) := hBridge9.trans hBridge8
  have hInt11 : (867993569527047158320553905897188906873562890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (808676386133362760805122752712597118222685885220513604056246308837890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (325173261031501721178964563569450999445488001 : Int) * (18032561133446954744001 : Int) * (808676386133362760805122752712597118222685885220513604056246308837890625 : Int) = (5863706708512859157594704527192924825165146141291736815441472232001 : Int) * 867993569527047158320553905897188906873562890625 * 931661724837425720850625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F03LogP2 * (q11EdgeS005G005082F03LogY ^ 2)) = N3.frac (5863706708512859157594704527192924825165146141291736815441472232001) (808676386133362760805122752712597118222685885220513604056246308837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (808676386133362760805122752712597118222685885220513604056246308837890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (808676386133362760805122752712597118222685885220513604056246308837890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5863706708512859157594704527192924825165146141291736815441472232001 : Int) * 808676386133362760805122752712597118222685885220513604056246308837890625 = (5863706708512859157594704527192924825165146141291736815441472232001 : Int) * 808676386133362760805122752712597118222685885220513604056246308837890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082F03LogP2 * (q11EdgeS005G005082F03LogY ^ 2)) = q11EdgeS005G005082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F03LogY ^ 2) 2 q11EdgeS005G005082F03LogP2 q11EdgeS005G005082F03LogP3 q11EdgeS005G005082F03LogP2_exact hBridge19
theorem q11EdgeS005G005082F03LogP4_exact : (q11EdgeS005G005082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G005082F03LogP4 := by
  have hBridge1 : q11EdgeS005G005082F03LogP4 = N3.frac (105737649689861155806745701915877587471728584072092425288323887610882301622385557034976001) (753412836740304849241709968766953306969365484058720595973293973822841986337194936377105712890625) := by simp only [q11EdgeS005G005082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082F03LogP3 = N3.frac (5863706708512859157594704527192924825165146141291736815441472232001) (808676386133362760805122752712597118222685885220513604056246308837890625) := by simp only [q11EdgeS005G005082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F03LogY = N3.frac (-134285372001) (965226255775) := by simp only [q11EdgeS005G005082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (965226255775 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (965226255775 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-134285372001 : Int) * (-134285372001 : Int) * (931661724837425720850625 : Int) = (18032561133446954744001 : Int) * 965226255775 * 965226255775 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogY) = N3.frac (18032561133446954744001) (931661724837425720850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F03LogY ^ 2) = (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogY) := pow_two q11EdgeS005G005082F03LogY
  have hBridge10 : (q11EdgeS005G005082F03LogY ^ 2) = N3.frac (18032561133446954744001) (931661724837425720850625) := hBridge9.trans hBridge8
  have hInt11 : (808676386133362760805122752712597118222685885220513604056246308837890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (753412836740304849241709968766953306969365484058720595973293973822841986337194936377105712890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5863706708512859157594704527192924825165146141291736815441472232001 : Int) * (18032561133446954744001 : Int) * (753412836740304849241709968766953306969365484058720595973293973822841986337194936377105712890625 : Int) = (105737649689861155806745701915877587471728584072092425288323887610882301622385557034976001 : Int) * 808676386133362760805122752712597118222685885220513604056246308837890625 * 931661724837425720850625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F03LogP3 * (q11EdgeS005G005082F03LogY ^ 2)) = N3.frac (105737649689861155806745701915877587471728584072092425288323887610882301622385557034976001) (753412836740304849241709968766953306969365484058720595973293973822841986337194936377105712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (753412836740304849241709968766953306969365484058720595973293973822841986337194936377105712890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (753412836740304849241709968766953306969365484058720595973293973822841986337194936377105712890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (105737649689861155806745701915877587471728584072092425288323887610882301622385557034976001 : Int) * 753412836740304849241709968766953306969365484058720595973293973822841986337194936377105712890625 = (105737649689861155806745701915877587471728584072092425288323887610882301622385557034976001 : Int) * 753412836740304849241709968766953306969365484058720595973293973822841986337194936377105712890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082F03LogP3 * (q11EdgeS005G005082F03LogY ^ 2)) = q11EdgeS005G005082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F03LogY ^ 2) 3 q11EdgeS005G005082F03LogP3 q11EdgeS005G005082F03LogP4 q11EdgeS005G005082F03LogP3_exact hBridge19
theorem q11EdgeS005G005082F03LogP5_exact : (q11EdgeS005G005082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G005082F03LogP5 := by
  have hBridge1 : q11EdgeS005G005082F03LogP5 = N3.frac (1906720632139419726515579113521895819257218723809216672356831930520610441874907633152837960835856616130133720001) (701925902992130244035455637857358109210653189541833712850625653849813849320533269086875219605957096826820468902587890625) := by simp only [q11EdgeS005G005082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082F03LogP4 = N3.frac (105737649689861155806745701915877587471728584072092425288323887610882301622385557034976001) (753412836740304849241709968766953306969365484058720595973293973822841986337194936377105712890625) := by simp only [q11EdgeS005G005082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F03LogY = N3.frac (-134285372001) (965226255775) := by simp only [q11EdgeS005G005082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (965226255775 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (965226255775 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-134285372001 : Int) * (-134285372001 : Int) * (931661724837425720850625 : Int) = (18032561133446954744001 : Int) * 965226255775 * 965226255775 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogY) = N3.frac (18032561133446954744001) (931661724837425720850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F03LogY ^ 2) = (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogY) := pow_two q11EdgeS005G005082F03LogY
  have hBridge10 : (q11EdgeS005G005082F03LogY ^ 2) = N3.frac (18032561133446954744001) (931661724837425720850625) := hBridge9.trans hBridge8
  have hInt11 : (753412836740304849241709968766953306969365484058720595973293973822841986337194936377105712890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (701925902992130244035455637857358109210653189541833712850625653849813849320533269086875219605957096826820468902587890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (105737649689861155806745701915877587471728584072092425288323887610882301622385557034976001 : Int) * (18032561133446954744001 : Int) * (701925902992130244035455637857358109210653189541833712850625653849813849320533269086875219605957096826820468902587890625 : Int) = (1906720632139419726515579113521895819257218723809216672356831930520610441874907633152837960835856616130133720001 : Int) * 753412836740304849241709968766953306969365484058720595973293973822841986337194936377105712890625 * 931661724837425720850625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F03LogP4 * (q11EdgeS005G005082F03LogY ^ 2)) = N3.frac (1906720632139419726515579113521895819257218723809216672356831930520610441874907633152837960835856616130133720001) (701925902992130244035455637857358109210653189541833712850625653849813849320533269086875219605957096826820468902587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (701925902992130244035455637857358109210653189541833712850625653849813849320533269086875219605957096826820468902587890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (701925902992130244035455637857358109210653189541833712850625653849813849320533269086875219605957096826820468902587890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1906720632139419726515579113521895819257218723809216672356831930520610441874907633152837960835856616130133720001 : Int) * 701925902992130244035455637857358109210653189541833712850625653849813849320533269086875219605957096826820468902587890625 = (1906720632139419726515579113521895819257218723809216672356831930520610441874907633152837960835856616130133720001 : Int) * 701925902992130244035455637857358109210653189541833712850625653849813849320533269086875219605957096826820468902587890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082F03LogP4 * (q11EdgeS005G005082F03LogY ^ 2)) = q11EdgeS005G005082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F03LogY ^ 2) 4 q11EdgeS005G005082F03LogP4 q11EdgeS005G005082F03LogP5 q11EdgeS005G005082F03LogP4_exact hBridge19
theorem q11EdgeS005G005082F03LogP6_exact : (q11EdgeS005G005082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G005082F03LogP6 := by
  have hBridge1 : q11EdgeS005G005082F03LogP6 = N3.frac (34383056363458708629557620678286993389235356752046244633788815338676905218416637092259334892856991720081175347226723365257944768464001) (653957497489715626887523861869553854005994253590628687605413287602575550556258835516051062098273424845410459272900524211012373030185699462890625) := by simp only [q11EdgeS005G005082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082F03LogP5 = N3.frac (1906720632139419726515579113521895819257218723809216672356831930520610441874907633152837960835856616130133720001) (701925902992130244035455637857358109210653189541833712850625653849813849320533269086875219605957096826820468902587890625) := by simp only [q11EdgeS005G005082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F03LogY = N3.frac (-134285372001) (965226255775) := by simp only [q11EdgeS005G005082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (965226255775 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (965226255775 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-134285372001 : Int) * (-134285372001 : Int) * (931661724837425720850625 : Int) = (18032561133446954744001 : Int) * 965226255775 * 965226255775 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogY) = N3.frac (18032561133446954744001) (931661724837425720850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F03LogY ^ 2) = (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogY) := pow_two q11EdgeS005G005082F03LogY
  have hBridge10 : (q11EdgeS005G005082F03LogY ^ 2) = N3.frac (18032561133446954744001) (931661724837425720850625) := hBridge9.trans hBridge8
  have hInt11 : (701925902992130244035455637857358109210653189541833712850625653849813849320533269086875219605957096826820468902587890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (653957497489715626887523861869553854005994253590628687605413287602575550556258835516051062098273424845410459272900524211012373030185699462890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1906720632139419726515579113521895819257218723809216672356831930520610441874907633152837960835856616130133720001 : Int) * (18032561133446954744001 : Int) * (653957497489715626887523861869553854005994253590628687605413287602575550556258835516051062098273424845410459272900524211012373030185699462890625 : Int) = (34383056363458708629557620678286993389235356752046244633788815338676905218416637092259334892856991720081175347226723365257944768464001 : Int) * 701925902992130244035455637857358109210653189541833712850625653849813849320533269086875219605957096826820468902587890625 * 931661724837425720850625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F03LogP5 * (q11EdgeS005G005082F03LogY ^ 2)) = N3.frac (34383056363458708629557620678286993389235356752046244633788815338676905218416637092259334892856991720081175347226723365257944768464001) (653957497489715626887523861869553854005994253590628687605413287602575550556258835516051062098273424845410459272900524211012373030185699462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (653957497489715626887523861869553854005994253590628687605413287602575550556258835516051062098273424845410459272900524211012373030185699462890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (653957497489715626887523861869553854005994253590628687605413287602575550556258835516051062098273424845410459272900524211012373030185699462890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34383056363458708629557620678286993389235356752046244633788815338676905218416637092259334892856991720081175347226723365257944768464001 : Int) * 653957497489715626887523861869553854005994253590628687605413287602575550556258835516051062098273424845410459272900524211012373030185699462890625 = (34383056363458708629557620678286993389235356752046244633788815338676905218416637092259334892856991720081175347226723365257944768464001 : Int) * 653957497489715626887523861869553854005994253590628687605413287602575550556258835516051062098273424845410459272900524211012373030185699462890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082F03LogP5 * (q11EdgeS005G005082F03LogY ^ 2)) = q11EdgeS005G005082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F03LogY ^ 2) 5 q11EdgeS005G005082F03LogP5 q11EdgeS005G005082F03LogP6 q11EdgeS005G005082F03LogP5_exact hBridge19
def q11EdgeS005G005082F03LogPositive : QI := ⟨((218917793363 : Rat) / 68719476736), ((3502684693843 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G005082F03LogPositive_exact : logPos q11EdgeS005G005082F03LogArgument q11EdgeS005G005082F03LogK = q11EdgeS005G005082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G005082F03LogArgument q11EdgeS005G005082F03LogK q11EdgeS005G005082F03LogDown q11EdgeS005G005082F03LogUp q11EdgeS005G005082F03LogY q11EdgeS005G005082F03LogH0 q11EdgeS005G005082F03LogP6 q11EdgeS005G005082F03LogPositive
    q11EdgeS005G005082F03LogDown_exact q11EdgeS005G005082F03LogUp_exact q11EdgeS005G005082F03LogY_exact q11EdgeS005G005082F03LogH0_exact q11EdgeS005G005082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082F03LogDown = N3.frac (415470441887) (549755813888) := by simp only [q11EdgeS005G005082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082F03LogUp = N3.frac (830940883775) (1099511627776) := by simp only [q11EdgeS005G005082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G005082F03LogY = N3.frac (-134285372001) (965226255775) := by simp only [q11EdgeS005G005082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G005082F03LogH0 = N3.frac (4945555212771095117183713719407389205087921881605643491560848607330544993465221585342555509091983154308741269821725693012) (4913481320944911708248189465001506764474572326792835989954379576948696945243732883608126537241699677787743282318115234375) := by simp only [q11EdgeS005G005082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G005082F03LogP6 = N3.frac (34383056363458708629557620678286993389235356752046244633788815338676905218416637092259334892856991720081175347226723365257944768464001) (653957497489715626887523861869553854005994253590628687605413287602575550556258835516051062098273424845410459272900524211012373030185699462890625) := by simp only [q11EdgeS005G005082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (415470441887 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G005082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (965226255775 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-134285372001 : Int) * 1 < (0 : Int) * 965226255775 := by decide +kernel
  have hBridge16 : q11EdgeS005G005082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G005082F03LogY) = N3.frac (134285372001) (965226255775) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-134285372001) (965226255775))
  have hInt18 : (965226255775 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4913481320944911708248189465001506764474572326792835989954379576948696945243732883608126537241699677787743282318115234375 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4742621178236058213190359101726204779007126232184678796677331312121319251722788486029315849904221876188087383578823130130767822265625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-134285372001 : Int) * (4945555212771095117183713719407389205087921881605643491560848607330544993465221585342555509091983154308741269821725693012 : Int) * (4742621178236058213190359101726204779007126232184678796677331312121319251722788486029315849904221876188087383578823130130767822265625 : Int) = (-664115721498451213871169684269308592673423271783441715445233059362625010017545394643620035554408895603174707424071549637895946157012 : Int) * 965226255775 * 4913481320944911708248189465001506764474572326792835989954379576948696945243732883608126537241699677787743282318115234375 := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogH0) = N3.frac (-664115721498451213871169684269308592673423271783441715445233059362625010017545394643620035554408895603174707424071549637895946157012) (4742621178236058213190359101726204779007126232184678796677331312121319251722788486029315849904221876188087383578823130130767822265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4742621178236058213190359101726204779007126232184678796677331312121319251722788486029315849904221876188087383578823130130767822265625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4742621178236058213190359101726204779007126232184678796677331312121319251722788486029315849904221876188087383578823130130767822265625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-664115721498451213871169684269308592673423271783441715445233059362625010017545394643620035554408895603174707424071549637895946157012 : Int) * (4742621178236058213190359101726204779007126232184678796677331312121319251722788486029315849904221876188087383578823130130767822265625 : Int) = (-1328231442996902427742339368538617185346846543566883430890466118725250020035090789287240071108817791206349414848143099275791892314024 : Int) * 1 * 4742621178236058213190359101726204779007126232184678796677331312121319251722788486029315849904221876188087383578823130130767822265625 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogH0)) = N3.frac (-1328231442996902427742339368538617185346846543566883430890466118725250020035090789287240071108817791206349414848143099275791892314024) (4742621178236058213190359101726204779007126232184678796677331312121319251722788486029315849904221876188087383578823130130767822265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (965226255775 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (653957497489715626887523861869553854005994253590628687605413287602575550556258835516051062098273424845410459272900524211012373030185699462890625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (631216946737987176110151574253317757971926817799448377765675218214067224909976934296919556582828472955721395797004901908230208842123733745515346527099609375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (134285372001 : Int) * (34383056363458708629557620678286993389235356752046244633788815338676905218416637092259334892856991720081175347226723365257944768464001 : Int) * (631216946737987176110151574253317757971926817799448377765675218214067224909976934296919556582828472955721395797004901908230208842123733745515346527099609375 : Int) = (4617141514298402951323213996848218850713297670390477078603381081827323020402496268141459743652140610824877493419650890791981712553900187661836001 : Int) * 965226255775 * 653957497489715626887523861869553854005994253590628687605413287602575550556258835516051062098273424845410459272900524211012373030185699462890625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G005082F03LogY) * q11EdgeS005G005082F03LogP6) = N3.frac (4617141514298402951323213996848218850713297670390477078603381081827323020402496268141459743652140610824877493419650890791981712553900187661836001) (631216946737987176110151574253317757971926817799448377765675218214067224909976934296919556582828472955721395797004901908230208842123733745515346527099609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (965226255775 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (965226255775 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-134285372001 : Int) * (-134285372001 : Int) * (931661724837425720850625 : Int) = (18032561133446954744001 : Int) * 965226255775 * 965226255775 := by decide +kernel
  have hBridge37 : (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogY) = N3.frac (18032561133446954744001) (931661724837425720850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G005082F03LogY ^ 2) = (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogY) := pow_two q11EdgeS005G005082F03LogY
  have hBridge39 : (q11EdgeS005G005082F03LogY ^ 2) = N3.frac (18032561133446954744001) (931661724837425720850625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 931661724837425720850625 - (18032561133446954744001 : Int) * 1) * (931661724837425720850625 : Int) = (913629163703978766106624 : Int) * 1 * 931661724837425720850625 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G005082F03LogY ^ 2)) = N3.frac (913629163703978766106624) (931661724837425720850625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (631216946737987176110151574253317757971926817799448377765675218214067224909976934296919556582828472955721395797004901908230208842123733745515346527099609375 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (931661724837425720850625 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (618999574405226898128878129130528531694881667085346576989801839791260635957789785065782369968606353468888144942751773489297240867471360000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (913629163703978766106624 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (4617141514298402951323213996848218850713297670390477078603381081827323020402496268141459743652140610824877493419650890791981712553900187661836001 : Int) * 931661724837425720850625 * (618999574405226898128878129130528531694881667085346576989801839791260635957789785065782369968606353468888144942751773489297240867471360000000000000000000000 : Int) = (4617141514298402951323213996848218850713297670390477078603381081827323020402496268141459743652140610824877493419650890791981712553900187661836001 : Int) * 631216946737987176110151574253317757971926817799448377765675218214067224909976934296919556582828472955721395797004901908230208842123733745515346527099609375 * (913629163703978766106624 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G005082F03LogY) * q11EdgeS005G005082F03LogP6) / ((1 : Rat) - (q11EdgeS005G005082F03LogY ^ 2))) = N3.frac (4617141514298402951323213996848218850713297670390477078603381081827323020402496268141459743652140610824877493419650890791981712553900187661836001) (618999574405226898128878129130528531694881667085346576989801839791260635957789785065782369968606353468888144942751773489297240867471360000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (618999574405226898128878129130528531694881667085346576989801839791260635957789785065782369968606353468888144942751773489297240867471360000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (309499787202613449064439064565264265847440833542673288494900919895630317978894892532891184984303176734444072471375886744648620433735680000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (4617141514298402951323213996848218850713297670390477078603381081827323020402496268141459743652140610824877493419650890791981712553900187661836001 : Int) * (309499787202613449064439064565264265847440833542673288494900919895630317978894892532891184984303176734444072471375886744648620433735680000000000000000000000 : Int) = (4617141514298402951323213996848218850713297670390477078603381081827323020402496268141459743652140610824877493419650890791981712553900187661836001 : Int) * 1 * 618999574405226898128878129130528531694881667085346576989801839791260635957789785065782369968606353468888144942751773489297240867471360000000000000000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G005082F03LogY) * q11EdgeS005G005082F03LogP6) / ((1 : Rat) - (q11EdgeS005G005082F03LogY ^ 2)))) = N3.frac (4617141514298402951323213996848218850713297670390477078603381081827323020402496268141459743652140610824877493419650890791981712553900187661836001) (309499787202613449064439064565264265847440833542673288494900919895630317978894892532891184984303176734444072471375886744648620433735680000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS005G005082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G005082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G005082F03LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G005082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((830940883775 : Int) * 549755813888 - (415470441887 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G005082F03LogUp - q11EdgeS005G005082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (830940883774 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (415470441887 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (830940883774 : Int) = (1 : Int) * 1099511627776 * (415470441887 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G005082F03LogUp - q11EdgeS005G005082F03LogDown) / q11EdgeS005G005082F03LogDown) = N3.frac (1) (830940883774) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4742621178236058213190359101726204779007126232184678796677331312121319251722788486029315849904221876188087383578823130130767822265625 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (309499787202613449064439064565264265847440833542673288494900919895630317978894892532891184984303176734444072471375886744648620433735680000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (433299702083658828690214690391369972186417166959742603892861287853882445170452849546047658978024447428221701459926241442508068607229952000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1328231442996902427742339368538617185346846543566883430890466118725250020035090789287240071108817791206349414848143099275791892314024 : Int) * 309499787202613449064439064565264265847440833542673288494900919895630317978894892532891184984303176734444072471375886744648620433735680000000000000000000000 - (4617141514298402951323213996848218850713297670390477078603381081827323020402496268141459743652140610824877493419650890791981712553900187661836001 : Int) * 4742621178236058213190359101726204779007126232184678796677331312121319251722788486029315849904221876188087383578823130130767822265625) * (433299702083658828690214690391369972186417166959742603892861287853882445170452849546047658978024447428221701459926241442508068607229952000000000000000000000 : Int) = (-121351098253522889019605920054096830725436447851636874137049358583664813627625181231988500917780892203239623043899513740264642163649150409888013736774019899 : Int) * 4742621178236058213190359101726204779007126232184678796677331312121319251722788486029315849904221876188087383578823130130767822265625 * 309499787202613449064439064565264265847440833542673288494900919895630317978894892532891184984303176734444072471375886744648620433735680000000000000000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082F03LogY) * q11EdgeS005G005082F03LogP6) / ((1 : Rat) - (q11EdgeS005G005082F03LogY ^ 2))))) = N3.frac (-121351098253522889019605920054096830725436447851636874137049358583664813627625181231988500917780892203239623043899513740264642163649150409888013736774019899) (433299702083658828690214690391369972186417166959742603892861287853882445170452849546047658978024447428221701459926241442508068607229952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G005082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (433299702083658828690214690391369972186417166959742603892861287853882445170452849546047658978024447428221701459926241442508068607229952000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (433299702083658828690214690391369972186417166959742603892861287853882445170452849546047658978024447428221701459926241442508068607229952000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-121351098253522889019605920054096830725436447851636874137049358583664813627625181231988500917780892203239623043899513740264642163649150409888013736774019899 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 433299702083658828690214690391369972186417166959742603892861287853882445170452849546047658978024447428221701459926241442508068607229952000000000000000000000) * (433299702083658828690214690391369972186417166959742603892861287853882445170452849546047658978024447428221701459926241442508068607229952000000000000000000000 : Int) = (1380351235930238995691662423394689440319803599569267145723487868049096943703411426925616364638670768305802986957779525189366356700705838255760984842776270021 : Int) * 433299702083658828690214690391369972186417166959742603892861287853882445170452849546047658978024447428221701459926241442508068607229952000000000000000000000 * 200000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082F03LogY) * q11EdgeS005G005082F03LogP6) / ((1 : Rat) - (q11EdgeS005G005082F03LogY ^ 2))))) + ((q11EdgeS005G005082F03LogK : Rat) * L2.lo)) = N3.frac (1380351235930238995691662423394689440319803599569267145723487868049096943703411426925616364638670768305802986957779525189366356700705838255760984842776270021) (433299702083658828690214690391369972186417166959742603892861287853882445170452849546047658978024447428221701459926241442508068607229952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4742621178236058213190359101726204779007126232184678796677331312121319251722788486029315849904221876188087383578823130130767822265625 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (309499787202613449064439064565264265847440833542673288494900919895630317978894892532891184984303176734444072471375886744648620433735680000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (2166498510418294143451073451956849860932085834798713019464306439269412225852264247730238294890122237141108507299631207212540343036149760000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1328231442996902427742339368538617185346846543566883430890466118725250020035090789287240071108817791206349414848143099275791892314024 : Int) * 309499787202613449064439064565264265847440833542673288494900919895630317978894892532891184984303176734444072471375886744648620433735680000000000000000000000 + (4617141514298402951323213996848218850713297670390477078603381081827323020402496268141459743652140610824877493419650890791981712553900187661836001 : Int) * 4742621178236058213190359101726204779007126232184678796677331312121319251722788486029315849904221876188087383578823130130767822265625) * (2166498510418294143451073451956849860932085834798713019464306439269412225852264247730238294890122237141108507299631207212540343036149760000000000000000000000 : Int) = (-606755491202974463897851958951959157671307175348198203299780113817876732992543383874307556834924024605068146667949283793448098347158008073685466056604395481 : Int) * 4742621178236058213190359101726204779007126232184678796677331312121319251722788486029315849904221876188087383578823130130767822265625 * 309499787202613449064439064565264265847440833542673288494900919895630317978894892532891184984303176734444072471375886744648620433735680000000000000000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082F03LogY) * q11EdgeS005G005082F03LogP6) / ((1 : Rat) - (q11EdgeS005G005082F03LogY ^ 2))))) = N3.frac (-606755491202974463897851958951959157671307175348198203299780113817876732992543383874307556834924024605068146667949283793448098347158008073685466056604395481) (2166498510418294143451073451956849860932085834798713019464306439269412225852264247730238294890122237141108507299631207212540343036149760000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2166498510418294143451073451956849860932085834798713019464306439269412225852264247730238294890122237141108507299631207212540343036149760000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (830940883774 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (2166498510418294143451073451956849860932085834798713019464306439269412225852264247730238294890122237141108507299631207212540343036149760000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-606755491202974463897851958951959157671307175348198203299780113817876732992543383874307556834924024605068146667949283793448098347158008073685466056604395481 : Int) * 830940883774 + (1 : Int) * 2166498510418294143451073451956849860932085834798713019464306439269412225852264247730238294890122237141108507299631207212540343036149760000000000000000000000) * (2166498510418294143451073451956849860932085834798713019464306439269412225852264247730238294890122237141108507299631207212540343036149760000000000000000000000 : Int) = (-606755491200367180332048329256777744786262697054177785441453470865685530246928301049280412104630102752576232723558167446918657991051768073685466056604395481 : Int) * 2166498510418294143451073451956849860932085834798713019464306439269412225852264247730238294890122237141108507299631207212540343036149760000000000000000000000 * 830940883774 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082F03LogY) * q11EdgeS005G005082F03LogP6) / ((1 : Rat) - (q11EdgeS005G005082F03LogY ^ 2))))) + ((q11EdgeS005G005082F03LogUp - q11EdgeS005G005082F03LogDown) / q11EdgeS005G005082F03LogDown)) = N3.frac (-606755491200367180332048329256777744786262697054177785441453470865685530246928301049280412104630102752576232723558167446918657991051768073685466056604395481) (2166498510418294143451073451956849860932085834798713019464306439269412225852264247730238294890122237141108507299631207212540343036149760000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G005082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2166498510418294143451073451956849860932085834798713019464306439269412225852264247730238294890122237141108507299631207212540343036149760000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (2166498510418294143451073451956849860932085834798713019464306439269412225852264247730238294890122237141108507299631207212540343036149760000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-606755491200367180332048329256777744786262697054177785441453470865685530246928301049280412104630102752576232723558167446918657991051768073685466056604395481 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 2166498510418294143451073451956849860932085834798713019464306439269412225852264247730238294890122237141108507299631207212540343036149760000000000000000000000) * (2166498510418294143451073451956849860932085834798713019464306439269412225852264247730238294890122237141108507299631207212540343036149760000000000000000000000 : Int) = (6901756179718442243235125880539245081157192907310126563165893091472116821505576271935090976806889521031288008759287638386941878867221331290622228556327802919 : Int) * 2166498510418294143451073451956849860932085834798713019464306439269412225852264247730238294890122237141108507299631207212540343036149760000000000000000000000 * 100000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082F03LogY) * q11EdgeS005G005082F03LogP6) / ((1 : Rat) - (q11EdgeS005G005082F03LogY ^ 2))))) + ((q11EdgeS005G005082F03LogUp - q11EdgeS005G005082F03LogDown) / q11EdgeS005G005082F03LogDown)) + ((q11EdgeS005G005082F03LogK : Rat) * L2.hi)) = N3.frac (6901756179718442243235125880539245081157192907310126563165893091472116821505576271935090976806889521031288008759287638386941878867221331290622228556327802919) (2166498510418294143451073451956849860932085834798713019464306439269412225852264247730238294890122237141108507299631207212540343036149760000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (433299702083658828690214690391369972186417166959742603892861287853882445170452849546047658978024447428221701459926241442508068607229952000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (3502684693808 : Int) * 433299702083658828690214690391369972186417166959742603892861287853882445170452849546047658978024447428221701459926241442508068607229952000000000000000000000 ≤ (1380351235930238995691662423394689440319803599569267145723487868049096943703411426925616364638670768305802986957779525189366356700705838255760984842776270021 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (1380351235930238995691662423394689440319803599569267145723487868049096943703411426925616364638670768305802986957779525189366356700705838255760984842776270021 : Int) * 1099511627776 < ((3502684693808 : Int)+1) * 433299702083658828690214690391369972186417166959742603892861287853882445170452849546047658978024447428221701459926241442508068607229952000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082F03LogY) * q11EdgeS005G005082F03LogP6) / ((1 : Rat) - (q11EdgeS005G005082F03LogY ^ 2))))) + ((q11EdgeS005G005082F03LogK : Rat) * L2.lo))) = N3.frac (3502684693808) 1099511627776 := root129_rdn_cert (3502684693808 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2166498510418294143451073451956849860932085834798713019464306439269412225852264247730238294890122237141108507299631207212540343036149760000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((3502684693843 : Int)-1) * 2166498510418294143451073451956849860932085834798713019464306439269412225852264247730238294890122237141108507299631207212540343036149760000000000000000000000 < (6901756179718442243235125880539245081157192907310126563165893091472116821505576271935090976806889521031288008759287638386941878867221331290622228556327802919 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (6901756179718442243235125880539245081157192907310126563165893091472116821505576271935090976806889521031288008759287638386941878867221331290622228556327802919 : Int) * 1099511627776 ≤ (3502684693843 : Int) * 2166498510418294143451073451956849860932085834798713019464306439269412225852264247730238294890122237141108507299631207212540343036149760000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082F03LogY) * q11EdgeS005G005082F03LogP6) / ((1 : Rat) - (q11EdgeS005G005082F03LogY ^ 2))))) + ((q11EdgeS005G005082F03LogUp - q11EdgeS005G005082F03LogDown) / q11EdgeS005G005082F03LogDown)) + ((q11EdgeS005G005082F03LogK : Rat) * L2.hi))) = N3.frac (3502684693843) 1099511627776 := root129_rup_cert (3502684693843 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G005082F03LogPositive.lo = N3.frac (218917793363) (68719476736) := by simp only [q11EdgeS005G005082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G005082F03LogPositive.hi = N3.frac (3502684693843) (1099511627776) := by simp only [q11EdgeS005G005082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (3502684693808 : Int) * 68719476736 = (218917793363 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082F03LogY) * q11EdgeS005G005082F03LogP6) / ((1 : Rat) - (q11EdgeS005G005082F03LogY ^ 2))))) + ((q11EdgeS005G005082F03LogK : Rat) * L2.lo))) = q11EdgeS005G005082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (3502684693843 : Int) * 1099511627776 = (3502684693843 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G005082F03LogY * q11EdgeS005G005082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082F03LogY) * q11EdgeS005G005082F03LogP6) / ((1 : Rat) - (q11EdgeS005G005082F03LogY ^ 2))))) + ((q11EdgeS005G005082F03LogUp - q11EdgeS005G005082F03LogDown) / q11EdgeS005G005082F03LogDown)) + ((q11EdgeS005G005082F03LogK : Rat) * L2.hi))) = q11EdgeS005G005082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G005082F03LogValue : QI := ⟨((218917793363 : Rat) / 68719476736), ((3502684693843 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G005082F03LogValue_exact : logI q11EdgeS005G005082F03LogArgument = q11EdgeS005G005082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G005082F03LogArgument q11EdgeS005G005082F03LogK q11EdgeS005G005082F03LogPositive q11EdgeS005G005082F03LogValue q11EdgeS005G005082F03LogK_exact q11EdgeS005G005082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082F03LogArgument = N3.frac (3071402154568414183237035415309360113846201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (127003709306597597437112105862930025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 127003709306597597437112105862930025000000 < (3071402154568414183237035415309360113846201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G005082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082F03LogPositive.lo = N3.frac (218917793363) (68719476736) := by simp only [q11EdgeS005G005082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G005082F03LogPositive.hi = N3.frac (3502684693843) (1099511627776) := by simp only [q11EdgeS005G005082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G005082F03LogValue.lo = N3.frac (218917793363) (68719476736) := by simp only [q11EdgeS005G005082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G005082F03LogValue.hi = N3.frac (3502684693843) (1099511627776) := by simp only [q11EdgeS005G005082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (218917793363 : Int) * 68719476736 = (218917793363 : Int) * 68719476736 := by decide +kernel
  have hBridge16 : q11EdgeS005G005082F03LogPositive.lo = q11EdgeS005G005082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3502684693843 : Int) * 1099511627776 = (3502684693843 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G005082F03LogPositive.hi = q11EdgeS005G005082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G005082F03AtanMagnitude : Rat := ((568369215900261039367 : Rat) / 134993853490000000000)
def q11EdgeS005G005082F03AtanReduced : Rat := ((134993853490000000000 : Rat) / 568369215900261039367)
def q11EdgeS005G005082F03AtanRatio : Rat := ((-28393801940261039367 : Rat) / 2408470717091044157468)
def q11EdgeS005G005082F03AtanDown : Rat := ((-810143631 : Rat) / 68719476736)
def q11EdgeS005G005082F03AtanUp : Rat := ((-12962298095 : Rat) / 1099511627776)
def q11EdgeS005G005082F03AtanIndex : Nat := 1
theorem q11EdgeS005G005082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G005082F03AtanArgument = q11EdgeS005G005082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G005082F03AtanArgument = N3.frac (568369215900261039367) (134993853490000000000) := by simp only [q11EdgeS005G005082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (134993853490000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 134993853490000000000 ≤ (568369215900261039367 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G005082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G005082F03AtanMagnitude = N3.frac (568369215900261039367) (134993853490000000000) := by simp only [q11EdgeS005G005082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (134993853490000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (134993853490000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (568369215900261039367 : Int) * 134993853490000000000 = (568369215900261039367 : Int) * 134993853490000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G005082F03AtanArgument = q11EdgeS005G005082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G005082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G005082F03AtanMagnitude = q11EdgeS005G005082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G005082F03AtanMagnitude = N3.frac (568369215900261039367) (134993853490000000000) := by simp only [q11EdgeS005G005082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (134993853490000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 134993853490000000000 < (568369215900261039367 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G005082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (134993853490000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (568369215900261039367 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (568369215900261039367 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 134993853490000000000 * (568369215900261039367 : Int) = (134993853490000000000 : Int) * 1 * (568369215900261039367 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G005082F03AtanMagnitude) = N3.frac (134993853490000000000) (568369215900261039367) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G005082F03AtanReduced = N3.frac (134993853490000000000) (568369215900261039367) := by simp only [q11EdgeS005G005082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (568369215900261039367 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (568369215900261039367 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (134993853490000000000 : Int) * 568369215900261039367 = (134993853490000000000 : Int) * 568369215900261039367 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G005082F03AtanMagnitude) = q11EdgeS005G005082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G005082F03AtanIndex_exact : atIdx q11EdgeS005G005082F03AtanReduced = q11EdgeS005G005082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G005082F03AtanReduced = N3.frac (134993853490000000000) (568369215900261039367) := by simp only [q11EdgeS005G005082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (568369215900261039367 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 568369215900261039367 ≤ (134993853490000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G005082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (568369215900261039367 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (134993853490000000000 : Int) * 8 < (3 : Int) * 568369215900261039367 := by decide +kernel
  have hBridge25 : q11EdgeS005G005082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G005082F03AtanIndex]
theorem q11EdgeS005G005082F03AtanRatio_exact : (q11EdgeS005G005082F03AtanReduced - (q11EdgeS005G005082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G005082F03AtanReduced * ((q11EdgeS005G005082F03AtanIndex : Rat) / 4)) = q11EdgeS005G005082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G005082F03AtanReduced = N3.frac (134993853490000000000) (568369215900261039367) := by simp only [q11EdgeS005G005082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G005082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G005082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G005082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G005082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (568369215900261039367 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2273476863601044157468 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((134993853490000000000 : Int) * 4 - (1 : Int) * 568369215900261039367) * (2273476863601044157468 : Int) = (-28393801940261039367 : Int) * 568369215900261039367 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G005082F03AtanReduced - ((q11EdgeS005G005082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-28393801940261039367) (2273476863601044157468) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (568369215900261039367 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (568369215900261039367 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (134993853490000000000 : Int) * (1 : Int) * (568369215900261039367 : Int) = (33748463372500000000 : Int) * 568369215900261039367 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082F03AtanReduced * ((q11EdgeS005G005082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (33748463372500000000) (568369215900261039367) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (568369215900261039367 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (568369215900261039367 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 568369215900261039367 + (33748463372500000000 : Int) * 1) * (568369215900261039367 : Int) = (602117679272761039367 : Int) * 1 * 568369215900261039367 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G005082F03AtanReduced * ((q11EdgeS005G005082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (602117679272761039367) (568369215900261039367) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2273476863601044157468 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (568369215900261039367 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2408470717091044157468 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (602117679272761039367 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-28393801940261039367 : Int) * 568369215900261039367 * (2408470717091044157468 : Int) = (-28393801940261039367 : Int) * 2273476863601044157468 * (602117679272761039367 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G005082F03AtanReduced - ((q11EdgeS005G005082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G005082F03AtanReduced * ((q11EdgeS005G005082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-28393801940261039367) (2408470717091044157468) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G005082F03AtanRatio = N3.frac (-28393801940261039367) (2408470717091044157468) := by simp only [q11EdgeS005G005082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (2408470717091044157468 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (2408470717091044157468 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-28393801940261039367 : Int) * 2408470717091044157468 = (-28393801940261039367 : Int) * 2408470717091044157468 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G005082F03AtanReduced - ((q11EdgeS005G005082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G005082F03AtanReduced * ((q11EdgeS005G005082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G005082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G005082F03AtanDown_exact : rdn q11EdgeS005G005082F03AtanRatio = q11EdgeS005G005082F03AtanDown := by
  have hBridge1 : q11EdgeS005G005082F03AtanRatio = N3.frac (-28393801940261039367) (2408470717091044157468) := by simp only [q11EdgeS005G005082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2408470717091044157468 : Nat) := by decide +kernel
  have hInt3 : (-12962298096 : Int) * 2408470717091044157468 ≤ (-28393801940261039367 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-28393801940261039367 : Int) * 1099511627776 < ((-12962298096 : Int)+1) * 2408470717091044157468 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G005082F03AtanRatio) = N3.frac (-12962298096) 1099511627776 := root129_rdn_cert (-12962298096 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G005082F03AtanDown = N3.frac (-810143631) (68719476736) := by simp only [q11EdgeS005G005082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-12962298096 : Int) * 68719476736 = (-810143631 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G005082F03AtanRatio) = q11EdgeS005G005082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G005082F03AtanUp_exact : rup q11EdgeS005G005082F03AtanRatio = q11EdgeS005G005082F03AtanUp := by
  have hBridge1 : q11EdgeS005G005082F03AtanRatio = N3.frac (-28393801940261039367) (2408470717091044157468) := by simp only [q11EdgeS005G005082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2408470717091044157468 : Nat) := by decide +kernel
  have hInt3 : ((-12962298095 : Int)-1) * 2408470717091044157468 < (-28393801940261039367 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-28393801940261039367 : Int) * 1099511627776 ≤ (-12962298095 : Int) * 2408470717091044157468 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G005082F03AtanRatio) = N3.frac (-12962298095) 1099511627776 := root129_rup_cert (-12962298095 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G005082F03AtanUp = N3.frac (-12962298095) (1099511627776) := by simp only [q11EdgeS005G005082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-12962298095 : Int) * 1099511627776 = (-12962298095 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G005082F03AtanRatio) = q11EdgeS005G005082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G005082F03AtanH0 : Rat := ((82195182603732867615106388987026373655855700161251237555709574133048297342926196896035675575070633782247941207 : Rat) / (35 * 2 ^ 360))
def q11EdgeS005G005082F03AtanH1 : Rat := ((17404861900503496045369125393819638125306805570669669226572085526933570168088674740041819 : Rat) / (105 * 2 ^ 288))
def q11EdgeS005G005082F03AtanH2 : Rat := ((737112866048177217928859078551092457840858570918217237469732360727 : Rat) / (35 * 2 ^ 216))
def q11EdgeS005G005082F03AtanH3 : Rat := ((22298334794336113579386264073381283490839605 : Rat) / (7 * 2 ^ 144))
def q11EdgeS005G005082F03AtanH4 : Rat := ((4721829483385495324837 : Rat) / (9 * 2 ^ 72))
def q11EdgeS005G005082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G005082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G005082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G005082F03AtanP1 : Rat := ((656332702849864161 : Rat) / (1 * 2 ^ 72))
def q11EdgeS005G005082F03AtanP2 : Rat := ((430772616830208086966455136152233921 : Rat) / (1 * 2 ^ 144))
def q11EdgeS005G005082F03AtanP3 : Rat := ((282730155917879357525123758157735002136143591546405281 : Rat) / (1 * 2 ^ 216))
def q11EdgeS005G005082F03AtanP4 : Rat := ((185565047410745275583036234158369095299881258550403417670911678703034241 : Rat) / (1 * 2 ^ 288))
def q11EdgeS005G005082F03AtanP5 : Rat := ((121792409121557633885807052947157959207068459008909507507546685656940246920104945381736801 : Rat) / (1 * 2 ^ 360))
def q11EdgeS005G005082F03AtanP6 : Rat := ((79936341065348371891259828046971827447999995536281280321087171711188602487785913701845559491966873104688961 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS005G005082F03AtanH6_exact : hsum (-q11EdgeS005G005082F03AtanDown ^ 2) 6 0 = q11EdgeS005G005082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G005082F03AtanDown = N3.frac (-810143631) (68719476736) := by simp only [q11EdgeS005G005082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-810143631 : Int) * (-810143631 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (656332702849864161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G005082F03AtanDown * q11EdgeS005G005082F03AtanDown) = N3.frac (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F03AtanDown ^ 2) = (q11EdgeS005G005082F03AtanDown * q11EdgeS005G005082F03AtanDown) := pow_two q11EdgeS005G005082F03AtanDown
  have hBridge8 : (q11EdgeS005G005082F03AtanDown ^ 2) = N3.frac (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F03AtanDown ^ 2)) = N3.frac (-656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G005082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G005082F03AtanH5_exact : hsum (-q11EdgeS005G005082F03AtanDown ^ 2) 5 1 = q11EdgeS005G005082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G005082F03AtanDown = N3.frac (-810143631) (68719476736) := by simp only [q11EdgeS005G005082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-810143631 : Int) * (-810143631 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (656332702849864161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G005082F03AtanDown * q11EdgeS005G005082F03AtanDown) = N3.frac (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F03AtanDown ^ 2) = (q11EdgeS005G005082F03AtanDown * q11EdgeS005G005082F03AtanDown) := pow_two q11EdgeS005G005082F03AtanDown
  have hBridge8 : (q11EdgeS005G005082F03AtanDown ^ 2) = N3.frac (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F03AtanDown ^ 2)) = N3.frac (-656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-656332702849864161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G005082F03AtanDown ^ 2)) * q11EdgeS005G005082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G005082F03AtanDown ^ 2)) * q11EdgeS005G005082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G005082F03AtanDown ^ 2)) * q11EdgeS005G005082F03AtanH6)) = q11EdgeS005G005082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082F03AtanDown ^ 2) 5 0 q11EdgeS005G005082F03AtanH6 q11EdgeS005G005082F03AtanH5 q11EdgeS005G005082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2575ef3a3bc6161e : q11EdgeS005G005082F03AtanH4 = N3.frac (4721829483385495324837) (((9 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS005G005082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F03AtanH4_exact : hsum (-q11EdgeS005G005082F03AtanDown ^ 2) 4 2 = q11EdgeS005G005082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G005082F03AtanDown = N3.frac (-810143631) (68719476736) := by simp only [q11EdgeS005G005082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-810143631 : Int) * (-810143631 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (656332702849864161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G005082F03AtanDown * q11EdgeS005G005082F03AtanDown) = N3.frac (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F03AtanDown ^ 2) = (q11EdgeS005G005082F03AtanDown * q11EdgeS005G005082F03AtanDown) := pow_two q11EdgeS005G005082F03AtanDown
  have hBridge8 : (q11EdgeS005G005082F03AtanDown ^ 2) = N3.frac (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F03AtanDown ^ 2)) = N3.frac (-656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F03AtanH4 = N3.frac (4721829483385495324837) (((9 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_2575ef3a3bc6161e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-656332702849864161 : Int) * (1 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (-59666609349987651 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G005082F03AtanDown ^ 2)) * q11EdgeS005G005082F03AtanH5) = N3.frac (-59666609349987651) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 72 : Nat) : Int) + (-59666609349987651 : Int) * 9) * (((9 * 2 ^ 72 : Nat) : Int) : Int) = (4721829483385495324837 : Int) * 9 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G005082F03AtanDown ^ 2)) * q11EdgeS005G005082F03AtanH5)) = N3.frac (4721829483385495324837) (((9 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (4721829483385495324837 : Int) * ((9 * 2 ^ 72 : Nat) : Int) = (4721829483385495324837 : Int) * ((9 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G005082F03AtanDown ^ 2)) * q11EdgeS005G005082F03AtanH5)) = q11EdgeS005G005082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082F03AtanDown ^ 2) 4 1 q11EdgeS005G005082F03AtanH5 q11EdgeS005G005082F03AtanH4 q11EdgeS005G005082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3a3c4b37fb794a96 : q11EdgeS005G005082F03AtanH3 = N3.frac (22298334794336113579386264073381283490839605) (((7 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS005G005082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F03AtanH3_exact : hsum (-q11EdgeS005G005082F03AtanDown ^ 2) 3 3 = q11EdgeS005G005082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G005082F03AtanDown = N3.frac (-810143631) (68719476736) := by simp only [q11EdgeS005G005082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-810143631 : Int) * (-810143631 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (656332702849864161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G005082F03AtanDown * q11EdgeS005G005082F03AtanDown) = N3.frac (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F03AtanDown ^ 2) = (q11EdgeS005G005082F03AtanDown * q11EdgeS005G005082F03AtanDown) := pow_two q11EdgeS005G005082F03AtanDown
  have hBridge8 : (q11EdgeS005G005082F03AtanDown ^ 2) = N3.frac (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F03AtanDown ^ 2)) = N3.frac (-656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F03AtanH3 = N3.frac (22298334794336113579386264073381283490839605) (((7 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_3a3c4b37fb794a96
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082F03AtanH4 = N3.frac (4721829483385495324837) (((9 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_2575ef3a3bc6161e
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-656332702849864161 : Int) * (4721829483385495324837 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (-344343456358508878493457038154002162973 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((9 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082F03AtanDown ^ 2)) * q11EdgeS005G005082F03AtanH4) = N3.frac (-344343456358508878493457038154002162973) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 144 : Nat) : Int) + (-344343456358508878493457038154002162973 : Int) * 7) * (((7 * 2 ^ 144 : Nat) : Int) : Int) = (22298334794336113579386264073381283490839605 : Int) * 7 * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G005082F03AtanDown ^ 2)) * q11EdgeS005G005082F03AtanH4)) = N3.frac (22298334794336113579386264073381283490839605) (((7 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (22298334794336113579386264073381283490839605 : Int) * ((7 * 2 ^ 144 : Nat) : Int) = (22298334794336113579386264073381283490839605 : Int) * ((7 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G005082F03AtanDown ^ 2)) * q11EdgeS005G005082F03AtanH4)) = q11EdgeS005G005082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082F03AtanDown ^ 2) 3 2 q11EdgeS005G005082F03AtanH4 q11EdgeS005G005082F03AtanH3 q11EdgeS005G005082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bef8a081aab10a7b : q11EdgeS005G005082F03AtanH2 = N3.frac (737112866048177217928859078551092457840858570918217237469732360727) (((35 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS005G005082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F03AtanH2_exact : hsum (-q11EdgeS005G005082F03AtanDown ^ 2) 2 4 = q11EdgeS005G005082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G005082F03AtanDown = N3.frac (-810143631) (68719476736) := by simp only [q11EdgeS005G005082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-810143631 : Int) * (-810143631 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (656332702849864161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G005082F03AtanDown * q11EdgeS005G005082F03AtanDown) = N3.frac (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F03AtanDown ^ 2) = (q11EdgeS005G005082F03AtanDown * q11EdgeS005G005082F03AtanDown) := pow_two q11EdgeS005G005082F03AtanDown
  have hBridge8 : (q11EdgeS005G005082F03AtanDown ^ 2) = N3.frac (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F03AtanDown ^ 2)) = N3.frac (-656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F03AtanH2 = N3.frac (737112866048177217928859078551092457840858570918217237469732360727) (((35 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_bef8a081aab10a7b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082F03AtanH3 = N3.frac (22298334794336113579386264073381283490839605) (((7 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_3a3c4b37fb794a96
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-656332702849864161 : Int) * (22298334794336113579386264073381283490839605 : Int) * (((7 * 2 ^ 216 : Nat) : Int) : Int) = (-14635126344617791313423046920113678281419377125308262088896405 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((7 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082F03AtanDown ^ 2)) * q11EdgeS005G005082F03AtanH3) = N3.frac (-14635126344617791313423046920113678281419377125308262088896405) (((7 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((7 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 216 : Nat) : Int) + (-14635126344617791313423046920113678281419377125308262088896405 : Int) * 5) * (((35 * 2 ^ 216 : Nat) : Int) : Int) = (737112866048177217928859078551092457840858570918217237469732360727 : Int) * 5 * ((7 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G005082F03AtanDown ^ 2)) * q11EdgeS005G005082F03AtanH3)) = N3.frac (737112866048177217928859078551092457840858570918217237469732360727) (((35 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (737112866048177217928859078551092457840858570918217237469732360727 : Int) * ((35 * 2 ^ 216 : Nat) : Int) = (737112866048177217928859078551092457840858570918217237469732360727 : Int) * ((35 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G005082F03AtanDown ^ 2)) * q11EdgeS005G005082F03AtanH3)) = q11EdgeS005G005082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082F03AtanDown ^ 2) 2 3 q11EdgeS005G005082F03AtanH3 q11EdgeS005G005082F03AtanH2 q11EdgeS005G005082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f95dd0ef33967d81 : q11EdgeS005G005082F03AtanH1 = N3.frac (17404861900503496045369125393819638125306805570669669226572085526933570168088674740041819) (((105 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS005G005082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F03AtanH1_exact : hsum (-q11EdgeS005G005082F03AtanDown ^ 2) 1 5 = q11EdgeS005G005082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G005082F03AtanDown = N3.frac (-810143631) (68719476736) := by simp only [q11EdgeS005G005082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-810143631 : Int) * (-810143631 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (656332702849864161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G005082F03AtanDown * q11EdgeS005G005082F03AtanDown) = N3.frac (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F03AtanDown ^ 2) = (q11EdgeS005G005082F03AtanDown * q11EdgeS005G005082F03AtanDown) := pow_two q11EdgeS005G005082F03AtanDown
  have hBridge8 : (q11EdgeS005G005082F03AtanDown ^ 2) = N3.frac (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F03AtanDown ^ 2)) = N3.frac (-656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F03AtanH1 = N3.frac (17404861900503496045369125393819638125306805570669669226572085526933570168088674740041819) (((105 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_f95dd0ef33967d81
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082F03AtanH2 = N3.frac (737112866048177217928859078551092457840858570918217237469732360727) (((35 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_bef8a081aab10a7b
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-656332702849864161 : Int) * (737112866048177217928859078551092457840858570918217237469732360727 : Int) * (((35 * 2 ^ 288 : Nat) : Int) : Int) = (-483791279678810023084430439697092736386569079166961281384554775670742449997801205047 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((35 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082F03AtanDown ^ 2)) * q11EdgeS005G005082F03AtanH2) = N3.frac (-483791279678810023084430439697092736386569079166961281384554775670742449997801205047) (((35 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((35 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 288 : Nat) : Int) + (-483791279678810023084430439697092736386569079166961281384554775670742449997801205047 : Int) * 3) * (((105 * 2 ^ 288 : Nat) : Int) : Int) = (17404861900503496045369125393819638125306805570669669226572085526933570168088674740041819 : Int) * 3 * ((35 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G005082F03AtanDown ^ 2)) * q11EdgeS005G005082F03AtanH2)) = N3.frac (17404861900503496045369125393819638125306805570669669226572085526933570168088674740041819) (((105 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (17404861900503496045369125393819638125306805570669669226572085526933570168088674740041819 : Int) * ((105 * 2 ^ 288 : Nat) : Int) = (17404861900503496045369125393819638125306805570669669226572085526933570168088674740041819 : Int) * ((105 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G005082F03AtanDown ^ 2)) * q11EdgeS005G005082F03AtanH2)) = q11EdgeS005G005082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082F03AtanDown ^ 2) 1 4 q11EdgeS005G005082F03AtanH2 q11EdgeS005G005082F03AtanH1 q11EdgeS005G005082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_609f694a4e7de46a : q11EdgeS005G005082F03AtanH0 = N3.frac (82195182603732867615106388987026373655855700161251237555709574133048297342926196896035675575070633782247941207) (((35 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS005G005082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F03AtanH0_exact : hsum (-q11EdgeS005G005082F03AtanDown ^ 2) 0 6 = q11EdgeS005G005082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G005082F03AtanDown = N3.frac (-810143631) (68719476736) := by simp only [q11EdgeS005G005082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-810143631 : Int) * (-810143631 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (656332702849864161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G005082F03AtanDown * q11EdgeS005G005082F03AtanDown) = N3.frac (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F03AtanDown ^ 2) = (q11EdgeS005G005082F03AtanDown * q11EdgeS005G005082F03AtanDown) := pow_two q11EdgeS005G005082F03AtanDown
  have hBridge8 : (q11EdgeS005G005082F03AtanDown ^ 2) = N3.frac (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F03AtanDown ^ 2)) = N3.frac (-656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F03AtanH0 = N3.frac (82195182603732867615106388987026373655855700161251237555709574133048297342926196896035675575070633782247941207) (((35 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_609f694a4e7de46a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082F03AtanH1 = N3.frac (17404861900503496045369125393819638125306805570669669226572085526933570168088674740041819) (((105 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_f95dd0ef33967d81
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-656332702849864161 : Int) * (17404861900503496045369125393819638125306805570669669226572085526933570168088674740041819 : Int) * (((35 * 2 ^ 360 : Nat) : Int) : Int) = (-3807793351295361025431900600422302293189050539957919045609870579018536085098625193789368396270823869782953 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((105 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082F03AtanDown ^ 2)) * q11EdgeS005G005082F03AtanH1) = N3.frac (-3807793351295361025431900600422302293189050539957919045609870579018536085098625193789368396270823869782953) (((35 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 360 : Nat) : Int) + (-3807793351295361025431900600422302293189050539957919045609870579018536085098625193789368396270823869782953 : Int) * 1) * (((35 * 2 ^ 360 : Nat) : Int) : Int) = (82195182603732867615106388987026373655855700161251237555709574133048297342926196896035675575070633782247941207 : Int) * 1 * ((35 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G005082F03AtanDown ^ 2)) * q11EdgeS005G005082F03AtanH1)) = N3.frac (82195182603732867615106388987026373655855700161251237555709574133048297342926196896035675575070633782247941207) (((35 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (82195182603732867615106388987026373655855700161251237555709574133048297342926196896035675575070633782247941207 : Int) * ((35 * 2 ^ 360 : Nat) : Int) = (82195182603732867615106388987026373655855700161251237555709574133048297342926196896035675575070633782247941207 : Int) * ((35 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G005082F03AtanDown ^ 2)) * q11EdgeS005G005082F03AtanH1)) = q11EdgeS005G005082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082F03AtanDown ^ 2) 0 5 q11EdgeS005G005082F03AtanH1 q11EdgeS005G005082F03AtanH0 q11EdgeS005G005082F03AtanH1_exact hBridge33
theorem q11EdgeS005G005082F03AtanP0_exact : (q11EdgeS005G005082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G005082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G005082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G005082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_27f4c9f210926ac4 : q11EdgeS005G005082F03AtanP1 = N3.frac (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS005G005082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F03AtanP1_exact : (q11EdgeS005G005082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G005082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G005082F03AtanP1 = N3.frac (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_27f4c9f210926ac4
  have hBridge2 : q11EdgeS005G005082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F03AtanDown = N3.frac (-810143631) (68719476736) := by simp only [q11EdgeS005G005082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-810143631 : Int) * (-810143631 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (656332702849864161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G005082F03AtanDown * q11EdgeS005G005082F03AtanDown) = N3.frac (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F03AtanDown ^ 2) = (q11EdgeS005G005082F03AtanDown * q11EdgeS005G005082F03AtanDown) := pow_two q11EdgeS005G005082F03AtanDown
  have hBridge10 : (q11EdgeS005G005082F03AtanDown ^ 2) = N3.frac (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (656332702849864161 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (656332702849864161 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082F03AtanP0 * (q11EdgeS005G005082F03AtanDown ^ 2)) = N3.frac (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (656332702849864161 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (656332702849864161 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082F03AtanP0 * (q11EdgeS005G005082F03AtanDown ^ 2)) = q11EdgeS005G005082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F03AtanDown ^ 2) 0 q11EdgeS005G005082F03AtanP0 q11EdgeS005G005082F03AtanP1 q11EdgeS005G005082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_525ea3987949ea7a : q11EdgeS005G005082F03AtanP2 = N3.frac (430772616830208086966455136152233921) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS005G005082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F03AtanP2_exact : (q11EdgeS005G005082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G005082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G005082F03AtanP2 = N3.frac (430772616830208086966455136152233921) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_525ea3987949ea7a
  have hBridge2 : q11EdgeS005G005082F03AtanP1 = N3.frac (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_27f4c9f210926ac4
  have hBridge3 : q11EdgeS005G005082F03AtanDown = N3.frac (-810143631) (68719476736) := by simp only [q11EdgeS005G005082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-810143631 : Int) * (-810143631 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (656332702849864161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G005082F03AtanDown * q11EdgeS005G005082F03AtanDown) = N3.frac (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F03AtanDown ^ 2) = (q11EdgeS005G005082F03AtanDown * q11EdgeS005G005082F03AtanDown) := pow_two q11EdgeS005G005082F03AtanDown
  have hBridge10 : (q11EdgeS005G005082F03AtanDown ^ 2) = N3.frac (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (656332702849864161 : Int) * (656332702849864161 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (430772616830208086966455136152233921 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082F03AtanP1 * (q11EdgeS005G005082F03AtanDown ^ 2)) = N3.frac (430772616830208086966455136152233921) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (430772616830208086966455136152233921 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (430772616830208086966455136152233921 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082F03AtanP1 * (q11EdgeS005G005082F03AtanDown ^ 2)) = q11EdgeS005G005082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F03AtanDown ^ 2) 1 q11EdgeS005G005082F03AtanP1 q11EdgeS005G005082F03AtanP2 q11EdgeS005G005082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b704aae7d5a2eb8f : q11EdgeS005G005082F03AtanP3 = N3.frac (282730155917879357525123758157735002136143591546405281) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS005G005082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F03AtanP3_exact : (q11EdgeS005G005082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G005082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G005082F03AtanP3 = N3.frac (282730155917879357525123758157735002136143591546405281) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_b704aae7d5a2eb8f
  have hBridge2 : q11EdgeS005G005082F03AtanP2 = N3.frac (430772616830208086966455136152233921) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_525ea3987949ea7a
  have hBridge3 : q11EdgeS005G005082F03AtanDown = N3.frac (-810143631) (68719476736) := by simp only [q11EdgeS005G005082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-810143631 : Int) * (-810143631 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (656332702849864161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G005082F03AtanDown * q11EdgeS005G005082F03AtanDown) = N3.frac (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F03AtanDown ^ 2) = (q11EdgeS005G005082F03AtanDown * q11EdgeS005G005082F03AtanDown) := pow_two q11EdgeS005G005082F03AtanDown
  have hBridge10 : (q11EdgeS005G005082F03AtanDown ^ 2) = N3.frac (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (430772616830208086966455136152233921 : Int) * (656332702849864161 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (282730155917879357525123758157735002136143591546405281 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082F03AtanP2 * (q11EdgeS005G005082F03AtanDown ^ 2)) = N3.frac (282730155917879357525123758157735002136143591546405281) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (282730155917879357525123758157735002136143591546405281 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (282730155917879357525123758157735002136143591546405281 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082F03AtanP2 * (q11EdgeS005G005082F03AtanDown ^ 2)) = q11EdgeS005G005082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F03AtanDown ^ 2) 2 q11EdgeS005G005082F03AtanP2 q11EdgeS005G005082F03AtanP3 q11EdgeS005G005082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_23cf8a87bb92e03f : q11EdgeS005G005082F03AtanP4 = N3.frac (185565047410745275583036234158369095299881258550403417670911678703034241) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS005G005082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F03AtanP4_exact : (q11EdgeS005G005082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G005082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G005082F03AtanP4 = N3.frac (185565047410745275583036234158369095299881258550403417670911678703034241) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_23cf8a87bb92e03f
  have hBridge2 : q11EdgeS005G005082F03AtanP3 = N3.frac (282730155917879357525123758157735002136143591546405281) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_b704aae7d5a2eb8f
  have hBridge3 : q11EdgeS005G005082F03AtanDown = N3.frac (-810143631) (68719476736) := by simp only [q11EdgeS005G005082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-810143631 : Int) * (-810143631 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (656332702849864161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G005082F03AtanDown * q11EdgeS005G005082F03AtanDown) = N3.frac (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F03AtanDown ^ 2) = (q11EdgeS005G005082F03AtanDown * q11EdgeS005G005082F03AtanDown) := pow_two q11EdgeS005G005082F03AtanDown
  have hBridge10 : (q11EdgeS005G005082F03AtanDown ^ 2) = N3.frac (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (282730155917879357525123758157735002136143591546405281 : Int) * (656332702849864161 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (185565047410745275583036234158369095299881258550403417670911678703034241 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082F03AtanP3 * (q11EdgeS005G005082F03AtanDown ^ 2)) = N3.frac (185565047410745275583036234158369095299881258550403417670911678703034241) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (185565047410745275583036234158369095299881258550403417670911678703034241 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (185565047410745275583036234158369095299881258550403417670911678703034241 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082F03AtanP3 * (q11EdgeS005G005082F03AtanDown ^ 2)) = q11EdgeS005G005082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F03AtanDown ^ 2) 3 q11EdgeS005G005082F03AtanP3 q11EdgeS005G005082F03AtanP4 q11EdgeS005G005082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e341976908438a42 : q11EdgeS005G005082F03AtanP5 = N3.frac (121792409121557633885807052947157959207068459008909507507546685656940246920104945381736801) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS005G005082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F03AtanP5_exact : (q11EdgeS005G005082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G005082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G005082F03AtanP5 = N3.frac (121792409121557633885807052947157959207068459008909507507546685656940246920104945381736801) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_e341976908438a42
  have hBridge2 : q11EdgeS005G005082F03AtanP4 = N3.frac (185565047410745275583036234158369095299881258550403417670911678703034241) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_23cf8a87bb92e03f
  have hBridge3 : q11EdgeS005G005082F03AtanDown = N3.frac (-810143631) (68719476736) := by simp only [q11EdgeS005G005082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-810143631 : Int) * (-810143631 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (656332702849864161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G005082F03AtanDown * q11EdgeS005G005082F03AtanDown) = N3.frac (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F03AtanDown ^ 2) = (q11EdgeS005G005082F03AtanDown * q11EdgeS005G005082F03AtanDown) := pow_two q11EdgeS005G005082F03AtanDown
  have hBridge10 : (q11EdgeS005G005082F03AtanDown ^ 2) = N3.frac (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (185565047410745275583036234158369095299881258550403417670911678703034241 : Int) * (656332702849864161 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (121792409121557633885807052947157959207068459008909507507546685656940246920104945381736801 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082F03AtanP4 * (q11EdgeS005G005082F03AtanDown ^ 2)) = N3.frac (121792409121557633885807052947157959207068459008909507507546685656940246920104945381736801) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (121792409121557633885807052947157959207068459008909507507546685656940246920104945381736801 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (121792409121557633885807052947157959207068459008909507507546685656940246920104945381736801 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082F03AtanP4 * (q11EdgeS005G005082F03AtanDown ^ 2)) = q11EdgeS005G005082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F03AtanDown ^ 2) 4 q11EdgeS005G005082F03AtanP4 q11EdgeS005G005082F03AtanP5 q11EdgeS005G005082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8cce2bf4731878f1 : q11EdgeS005G005082F03AtanP6 = N3.frac (79936341065348371891259828046971827447999995536281280321087171711188602487785913701845559491966873104688961) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS005G005082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F03AtanP6_exact : (q11EdgeS005G005082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G005082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G005082F03AtanP6 = N3.frac (79936341065348371891259828046971827447999995536281280321087171711188602487785913701845559491966873104688961) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_8cce2bf4731878f1
  have hBridge2 : q11EdgeS005G005082F03AtanP5 = N3.frac (121792409121557633885807052947157959207068459008909507507546685656940246920104945381736801) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_e341976908438a42
  have hBridge3 : q11EdgeS005G005082F03AtanDown = N3.frac (-810143631) (68719476736) := by simp only [q11EdgeS005G005082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-810143631 : Int) * (-810143631 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (656332702849864161 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G005082F03AtanDown * q11EdgeS005G005082F03AtanDown) = N3.frac (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F03AtanDown ^ 2) = (q11EdgeS005G005082F03AtanDown * q11EdgeS005G005082F03AtanDown) := pow_two q11EdgeS005G005082F03AtanDown
  have hBridge10 : (q11EdgeS005G005082F03AtanDown ^ 2) = N3.frac (656332702849864161) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (121792409121557633885807052947157959207068459008909507507546685656940246920104945381736801 : Int) * (656332702849864161 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (79936341065348371891259828046971827447999995536281280321087171711188602487785913701845559491966873104688961 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082F03AtanP5 * (q11EdgeS005G005082F03AtanDown ^ 2)) = N3.frac (79936341065348371891259828046971827447999995536281280321087171711188602487785913701845559491966873104688961) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79936341065348371891259828046971827447999995536281280321087171711188602487785913701845559491966873104688961 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (79936341065348371891259828046971827447999995536281280321087171711188602487785913701845559491966873104688961 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082F03AtanP5 * (q11EdgeS005G005082F03AtanDown ^ 2)) = q11EdgeS005G005082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F03AtanDown ^ 2) 5 q11EdgeS005G005082F03AtanP5 q11EdgeS005G005082F03AtanP6 q11EdgeS005G005082F03AtanP5_exact hBridge19
def q11EdgeS005G005082F03AtanSeries : QI := ⟨((-4088005080392487090797764082568607026106571085656484353671960977891227118314001406058845081562846367678016186759665809259942463720054718660301 : Rat) / (455 * 2 ^ 468)), ((-4088005080077095913091516859097330445158615439740391547690322802492980043749480866487454133344807110047740915144179795614029194997449597190451 : Rat) / (455 * 2 ^ 468))⟩
def q11EdgeS005G005082F03AtanShifted : QI := ⟨((7711866498847321142113331685090977771641820381107707254348105992942224884676642261655391272065717883897871590739311500167680425737993573755510828054618561731 : Rat) / (43392181396484375 * 2 ^ 468)), ((7711866498877399188759430752573281176033565481948263165103334576556016009681243669529382813775167852980082876250455201450222234782964485784903921199795151677 : Rat) / (43392181396484375 * 2 ^ 468))⟩
def q11EdgeS005G005082F03AtanPositive : QI := ⟨((44236193223582769637125529501663583913114262261816184775287181033324244893974450237006653581275125812933507734059114687650278114917797441213180741568944135363 : Rat) / (43392181396484375 * 2 ^ 468)), ((44236193223612847683936984378923137885105978528951261717607863026494400877693090665194240561030373809572427483607639600097893397628193908722452956584630559549 : Rat) / (43392181396484375 * 2 ^ 468))⟩
def q11EdgeS005G005082F03AtanValue : QI := ⟨((735356817571 : Rat) / 549755813888), ((183839204393 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_335fbb18f3a2a568 : q11EdgeS005G005082F03AtanSeries.lo = N3.frac (-4088005080392487090797764082568607026106571085656484353671960977891227118314001406058845081562846367678016186759665809259942463720054718660301) (((455 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G005082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_67b27794fd22f55c : q11EdgeS005G005082F03AtanSeries.hi = N3.frac (-4088005080077095913091516859097330445158615439740391547690322802492980043749480866487454133344807110047740915144179795614029194997449597190451) (((455 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G005082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F03AtanSeries_exact : atser q11EdgeS005G005082F03AtanRatio = q11EdgeS005G005082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G005082F03AtanRatio q11EdgeS005G005082F03AtanDown q11EdgeS005G005082F03AtanUp q11EdgeS005G005082F03AtanH0 q11EdgeS005G005082F03AtanP6 q11EdgeS005G005082F03AtanSeries
    q11EdgeS005G005082F03AtanDown_exact q11EdgeS005G005082F03AtanUp_exact q11EdgeS005G005082F03AtanH0_exact q11EdgeS005G005082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082F03AtanDown = N3.frac (-810143631) (68719476736) := by simp only [q11EdgeS005G005082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082F03AtanUp = N3.frac (-12962298095) (1099511627776) := by simp only [q11EdgeS005G005082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G005082F03AtanH0 = N3.frac (82195182603732867615106388987026373655855700161251237555709574133048297342926196896035675575070633782247941207) (((35 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_609f694a4e7de46a
  have hBridge7 : q11EdgeS005G005082F03AtanP6 = N3.frac (79936341065348371891259828046971827447999995536281280321087171711188602487785913701845559491966873104688961) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_8cce2bf4731878f1
  have hInt8 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-810143631 : Int) * 1 < (0 : Int) * 68719476736 := by decide +kernel
  have hBridge11 : q11EdgeS005G005082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (-810143631 : Int) * (82195182603732867615106388987026373655855700161251237555709574133048297342926196896035675575070633782247941207 : Int) * (((35 * 2 ^ 396 : Nat) : Int) : Int) = (-66589903685296179523744600425247958246317681340683363096626119169611424707765881318375271715925736333821610431713502617 : Int) * 68719476736 * ((35 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G005082F03AtanDown * q11EdgeS005G005082F03AtanH0) = N3.frac (-66589903685296179523744600425247958246317681340683363096626119169611424707765881318375271715925736333821610431713502617) (((35 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G005082F03AtanDown) = N3.frac (810143631) (68719476736) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-810143631) (68719476736))
  have hInt18 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (810143631 : Int) * (79936341065348371891259828046971827447999995536281280321087171711188602487785913701845559491966873104688961 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (64759917599535738283923574258409394843428180071746708676654407157622817745270513277065812968048557908748957990157391 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G005082F03AtanDown) * q11EdgeS005G005082F03AtanP6) = N3.frac (64759917599535738283923574258409394843428180071746708676654407157622817745270513277065812968048557908748957990157391) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (64759917599535738283923574258409394843428180071746708676654407157622817745270513277065812968048557908748957990157391 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (64759917599535738283923574258409394843428180071746708676654407157622817745270513277065812968048557908748957990157391 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G005082F03AtanDown) * q11EdgeS005G005082F03AtanP6) / (13 : Rat)) = N3.frac (64759917599535738283923574258409394843428180071746708676654407157622817745270513277065812968048557908748957990157391) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((35 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt33 : ((-66589903685296179523744600425247958246317681340683363096626119169611424707765881318375271715925736333821610431713502617 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (64759917599535738283923574258409394843428180071746708676654407157622817745270513277065812968048557908748957990157391 : Int) * ((35 * 2 ^ 396 : Nat) : Int)) * (((455 * 2 ^ 468 : Nat) : Int) : Int) = (-4088005080392487090797764082568607026106571085656484353671960977891227118314001406058845081562846367678016186759665809259942463720054718660301 : Int) * ((35 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G005082F03AtanDown * q11EdgeS005G005082F03AtanH0) - (((-q11EdgeS005G005082F03AtanDown) * q11EdgeS005G005082F03AtanP6) / (13 : Rat))) = N3.frac (-4088005080392487090797764082568607026106571085656484353671960977891227118314001406058845081562846367678016186759665809259942463720054718660301) (((455 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((35 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt36 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt38 : ((-66589903685296179523744600425247958246317681340683363096626119169611424707765881318375271715925736333821610431713502617 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (64759917599535738283923574258409394843428180071746708676654407157622817745270513277065812968048557908748957990157391 : Int) * ((35 * 2 ^ 396 : Nat) : Int)) * (((455 * 2 ^ 468 : Nat) : Int) : Int) = (-4088005080392487090797759549374375058604891211006286265014321937918622096044394040250344047965604198742086792152758045860888851292995407642931 : Int) * ((35 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G005082F03AtanDown * q11EdgeS005G005082F03AtanH0) + (((-q11EdgeS005G005082F03AtanDown) * q11EdgeS005G005082F03AtanP6) / (13 : Rat))) = N3.frac (-4088005080392487090797759549374375058604891211006286265014321937918622096044394040250344047965604198742086792152758045860888851292995407642931) (((455 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-12962298095 : Int) * 68719476736 - (-810143631 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge44 : (q11EdgeS005G005082F03AtanUp - q11EdgeS005G005082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt48 : ((-4088005080392487090797759549374375058604891211006286265014321937918622096044394040250344047965604198742086792152758045860888851292995407642931 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 468 : Nat) : Int)) * (((455 * 2 ^ 468 : Nat) : Int) : Int) = (-4088005080077095913091516859097330445158615439740391547690322802492980043749480866487454133344807110047740915144179795614029194997449597190451 : Int) * ((455 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G005082F03AtanDown * q11EdgeS005G005082F03AtanH0) + (((-q11EdgeS005G005082F03AtanDown) * q11EdgeS005G005082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G005082F03AtanUp - q11EdgeS005G005082F03AtanDown)) = N3.frac (-4088005080077095913091516859097330445158615439740391547690322802492980043749480866487454133344807110047740915144179795614029194997449597190451) (((455 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G005082F03AtanSeries.lo = N3.frac (-4088005080392487090797764082568607026106571085656484353671960977891227118314001406058845081562846367678016186759665809259942463720054718660301) (((455 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_335fbb18f3a2a568
  have hBridge53 : q11EdgeS005G005082F03AtanSeries.hi = N3.frac (-4088005080077095913091516859097330445158615439740391547690322802492980043749480866487454133344807110047740915144179795614029194997449597190451) (((455 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_67b27794fd22f55c
  have hInt54 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt56 : (-4088005080392487090797764082568607026106571085656484353671960977891227118314001406058845081562846367678016186759665809259942463720054718660301 : Int) * ((455 * 2 ^ 468 : Nat) : Int) = (-4088005080392487090797764082568607026106571085656484353671960977891227118314001406058845081562846367678016186759665809259942463720054718660301 : Int) * ((455 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G005082F03AtanDown * q11EdgeS005G005082F03AtanH0) - (((-q11EdgeS005G005082F03AtanDown) * q11EdgeS005G005082F03AtanP6) / (13 : Rat))) = q11EdgeS005G005082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt60 : (-4088005080077095913091516859097330445158615439740391547690322802492980043749480866487454133344807110047740915144179795614029194997449597190451 : Int) * ((455 * 2 ^ 468 : Nat) : Int) = (-4088005080077095913091516859097330445158615439740391547690322802492980043749480866487454133344807110047740915144179795614029194997449597190451 : Int) * ((455 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G005082F03AtanDown * q11EdgeS005G005082F03AtanH0) + (((-q11EdgeS005G005082F03AtanDown) * q11EdgeS005G005082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G005082F03AtanUp - q11EdgeS005G005082F03AtanDown)) = q11EdgeS005G005082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_78c6792d0d0e733b : q11EdgeS005G005082F03AtanShifted.lo = N3.frac (7711866498847321142113331685090977771641820381107707254348105992942224884676642261655391272065717883897871590739311500167680425737993573755510828054618561731) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G005082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8eae0b14f590c359 : q11EdgeS005G005082F03AtanShifted.hi = N3.frac (7711866498877399188759430752573281176033565481948263165103334576556016009681243669529382813775167852980082876250455201450222234782964485784903921199795151677) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G005082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F03AtanShifted_exact : atanS q11EdgeS005G005082F03AtanReduced = q11EdgeS005G005082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G005082F03AtanReduced q11EdgeS005G005082F03AtanRatio q11EdgeS005G005082F03AtanIndex q11EdgeS005G005082F03AtanSeries q11EdgeS005G005082F03AtanShifted
    q11EdgeS005G005082F03AtanIndex_exact q11EdgeS005G005082F03AtanRatio_exact q11EdgeS005G005082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G005082F03AtanSeries.lo = N3.frac (-4088005080392487090797764082568607026106571085656484353671960977891227118314001406058845081562846367678016186759665809259942463720054718660301) (((455 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_335fbb18f3a2a568
  have hBridge9 : q11EdgeS005G005082F03AtanSeries.hi = N3.frac (-4088005080077095913091516859097330445158615439740391547690322802492980043749480866487454133344807110047740915144179795614029194997449597190451) (((455 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_67b27794fd22f55c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt12 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((244978663126864154172 : Int) * ((455 * 2 ^ 468 : Nat) : Int) + (-4088005080392487090797764082568607026106571085656484353671960977891227118314001406058845081562846367678016186759665809259942463720054718660301 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) = (7711866498847321142113331685090977771641820381107707254348105992942224884676642261655391272065717883897871590739311500167680425737993573755510828054618561731 : Int) * 1000000000000000000000 * ((455 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G005082F03AtanSeries.lo) = N3.frac (7711866498847321142113331685090977771641820381107707254348105992942224884676642261655391272065717883897871590739311500167680425737993573755510828054618561731) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt17 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : ((244978663126864154174 : Int) * ((455 * 2 ^ 468 : Nat) : Int) + (-4088005080077095913091516859097330445158615439740391547690322802492980043749480866487454133344807110047740915144179795614029194997449597190451 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) = (7711866498877399188759430752573281176033565481948263165103334576556016009681243669529382813775167852980082876250455201450222234782964485784903921199795151677 : Int) * 1000000000000000000000 * ((455 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G005082F03AtanSeries.hi) = N3.frac (7711866498877399188759430752573281176033565481948263165103334576556016009681243669529382813775167852980082876250455201450222234782964485784903921199795151677) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G005082F03AtanShifted.lo = N3.frac (7711866498847321142113331685090977771641820381107707254348105992942224884676642261655391272065717883897871590739311500167680425737993573755510828054618561731) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_78c6792d0d0e733b
  have hBridge21 : q11EdgeS005G005082F03AtanShifted.hi = N3.frac (7711866498877399188759430752573281176033565481948263165103334576556016009681243669529382813775167852980082876250455201450222234782964485784903921199795151677) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8eae0b14f590c359
  have hInt22 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (7711866498847321142113331685090977771641820381107707254348105992942224884676642261655391272065717883897871590739311500167680425737993573755510828054618561731 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) = (7711866498847321142113331685090977771641820381107707254348105992942224884676642261655391272065717883897871590739311500167680425737993573755510828054618561731 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G005082F03AtanSeries.lo) = q11EdgeS005G005082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt27 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt28 : (7711866498877399188759430752573281176033565481948263165103334576556016009681243669529382813775167852980082876250455201450222234782964485784903921199795151677 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) = (7711866498877399188759430752573281176033565481948263165103334576556016009681243669529382813775167852980082876250455201450222234782964485784903921199795151677 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G005082F03AtanSeries.hi) = q11EdgeS005G005082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G005082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8b2c12cf9accccba : q11EdgeS005G005082F03AtanPositive.lo = N3.frac (44236193223582769637125529501663583913114262261816184775287181033324244893974450237006653581275125812933507734059114687650278114917797441213180741568944135363) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G005082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3ebba2042fcac528 : q11EdgeS005G005082F03AtanPositive.hi = N3.frac (44236193223612847683936984378923137885105978528951261717607863026494400877693090665194240561030373809572427483607639600097893397628193908722452956584630559549) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G005082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F03AtanPositive_exact : atanP q11EdgeS005G005082F03AtanMagnitude = q11EdgeS005G005082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G005082F03AtanMagnitude q11EdgeS005G005082F03AtanReduced q11EdgeS005G005082F03AtanShifted q11EdgeS005G005082F03AtanPositive
    q11EdgeS005G005082F03AtanReduced_exact q11EdgeS005G005082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082F03AtanMagnitude = N3.frac (568369215900261039367) (134993853490000000000) := by simp only [q11EdgeS005G005082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (134993853490000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 134993853490000000000 < (568369215900261039367 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G005082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G005082F03AtanShifted.lo = N3.frac (7711866498847321142113331685090977771641820381107707254348105992942224884676642261655391272065717883897871590739311500167680425737993573755510828054618561731) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_78c6792d0d0e733b
  have hBridge24 : q11EdgeS005G005082F03AtanShifted.hi = N3.frac (7711866498877399188759430752573281176033565481948263165103334576556016009681243669529382813775167852980082876250455201450222234782964485784903921199795151677) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8eae0b14f590c359
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt32 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt33 : ((157079632679489661923 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) - (7711866498877399188759430752573281176033565481948263165103334576556016009681243669529382813775167852980082876250455201450222234782964485784903921199795151677 : Int) * 100000000000000000000) * (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) = (44236193223582769637125529501663583913114262261816184775287181033324244893974450237006653581275125812933507734059114687650278114917797441213180741568944135363 : Int) * 100000000000000000000 * ((43392181396484375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G005082F03AtanShifted.hi) = N3.frac (44236193223582769637125529501663583913114262261816184775287181033324244893974450237006653581275125812933507734059114687650278114917797441213180741568944135363) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt42 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt43 : ((314159265358979323847 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) - (7711866498847321142113331685090977771641820381107707254348105992942224884676642261655391272065717883897871590739311500167680425737993573755510828054618561731 : Int) * 200000000000000000000) * (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) = (44236193223612847683936984378923137885105978528951261717607863026494400877693090665194240561030373809572427483607639600097893397628193908722452956584630559549 : Int) * 200000000000000000000 * ((43392181396484375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G005082F03AtanShifted.lo) = N3.frac (44236193223612847683936984378923137885105978528951261717607863026494400877693090665194240561030373809572427483607639600097893397628193908722452956584630559549) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G005082F03AtanPositive.lo = N3.frac (44236193223582769637125529501663583913114262261816184775287181033324244893974450237006653581275125812933507734059114687650278114917797441213180741568944135363) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8b2c12cf9accccba
  have hBridge46 : q11EdgeS005G005082F03AtanPositive.hi = N3.frac (44236193223612847683936984378923137885105978528951261717607863026494400877693090665194240561030373809572427483607639600097893397628193908722452956584630559549) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3ebba2042fcac528
  have hInt47 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt48 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt49 : (44236193223582769637125529501663583913114262261816184775287181033324244893974450237006653581275125812933507734059114687650278114917797441213180741568944135363 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) = (44236193223582769637125529501663583913114262261816184775287181033324244893974450237006653581275125812933507734059114687650278114917797441213180741568944135363 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G005082F03AtanShifted.hi) = q11EdgeS005G005082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt52 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt53 : (44236193223612847683936984378923137885105978528951261717607863026494400877693090665194240561030373809572427483607639600097893397628193908722452956584630559549 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) = (44236193223612847683936984378923137885105978528951261717607863026494400877693090665194240561030373809572427483607639600097893397628193908722452956584630559549 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G005082F03AtanShifted.lo) = q11EdgeS005G005082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G005082F03AtanValue_exact : atanI q11EdgeS005G005082F03AtanArgument = q11EdgeS005G005082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G005082F03AtanArgument q11EdgeS005G005082F03AtanMagnitude q11EdgeS005G005082F03AtanPositive q11EdgeS005G005082F03AtanValue
    q11EdgeS005G005082F03AtanMagnitude_exact q11EdgeS005G005082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082F03AtanArgument = N3.frac (568369215900261039367) (134993853490000000000) := by simp only [q11EdgeS005G005082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (134993853490000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 134993853490000000000 ≤ (568369215900261039367 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G005082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082F03AtanPositive.lo = N3.frac (44236193223582769637125529501663583913114262261816184775287181033324244893974450237006653581275125812933507734059114687650278114917797441213180741568944135363) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8b2c12cf9accccba
  have hBridge10 : q11EdgeS005G005082F03AtanPositive.hi = N3.frac (44236193223612847683936984378923137885105978528951261717607863026494400877693090665194240561030373809572427483607639600097893397628193908722452956584630559549) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3ebba2042fcac528
  have hInt11 : 0 < ((43392181396484375 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt12 : (1470713635142 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) ≤ (44236193223582769637125529501663583913114262261816184775287181033324244893974450237006653581275125812933507734059114687650278114917797441213180741568944135363 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5302240555039688939954741970288078154984231860084588888668705323211156993855934343093726958531265929777349588302781766705668226900252972964554402581014642688 rfl
  have hInt13 : (44236193223582769637125529501663583913114262261816184775287181033324244893974450237006653581275125812933507734059114687650278114917797441213180741568944135363 : Int) * 1099511627776 < ((1470713635142 : Int)+1) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27768921400410424580039491288616128158106450051188382854139098739507930615303671168247965848944976303237345144782329329270156147201713875035445597418985357311 rfl
  have hBridge14 : (rdn q11EdgeS005G005082F03AtanPositive.lo) = N3.frac (1470713635142) 1099511627776 := root129_rdn_cert (1470713635142 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((43392181396484375 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt16 : ((1470713635144 : Int)-1) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) < (44236193223612847683936984378923137885105978528951261717607863026494400877693090665194240561030373809572427483607639600097893397628193908722452956584630559549 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5302240809575054078386982503722137507520450866829538446831221462800960174871722420028317014076654437095522440183034493052293042238475629951004033314690433023 rfl
  have hInt17 : (44236193223612847683936984378923137885105978528951261717607863026494400877693090665194240561030373809572427483607639600097893397628193908722452956584630559549 : Int) * 1099511627776 ≤ (1470713635144 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27768921145875059441607250755182068805570231044443433295976582599918127434287883091313375793399587795919172292902076602923531331863491218048995966685309566976 rfl
  have hBridge18 : (rup q11EdgeS005G005082F03AtanPositive.hi) = N3.frac (1470713635144) 1099511627776 := root129_rup_cert (1470713635144 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G005082F03AtanValue.lo = N3.frac (735356817571) (549755813888) := by simp only [q11EdgeS005G005082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G005082F03AtanValue.hi = N3.frac (183839204393) (137438953472) := by simp only [q11EdgeS005G005082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1470713635142 : Int) * 549755813888 = (735356817571 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G005082F03AtanPositive.lo) = q11EdgeS005G005082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1470713635144 : Int) * 137438953472 = (183839204393 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G005082F03AtanPositive.hi) = q11EdgeS005G005082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G005082F03 : EV := ⟨⟨((4790037531629 : Rat) / 1099511627776), ((1197509382929 : Rat) / 274877906944)⟩, ⟨((218917793363 : Rat) / 137438953472), ((3502684693843 : Rat) / 2199023255552)⟩, ⟨((735356817571 : Rat) / 549755813888), ((183839204393 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G005082F03AtU_exact : edge q11EdgeS005G005082F03U q11EdgeS005G005082Y = q11EdgeS005G005082F03 := by
  refine q11Edge082_exact q11EdgeS005G005082F03U q11EdgeS005G005082Y q11EdgeS005G005082F03LogArgument q11EdgeS005G005082F03AtanArgument q11EdgeS005G005082F03LogValue q11EdgeS005G005082F03AtanValue q11EdgeS005G005082F03
    q11EdgeS005G005082F03LogArgument_exact q11EdgeS005G005082F03AtanArgument_exact q11EdgeS005G005082F03LogValue_exact q11EdgeS005G005082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082F03U = N3.frac (1705107647700783118101) (356375797868763245000) := by simp only [q11EdgeS005G005082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 356375797868763245000 ≤ (1705107647700783118101 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G005082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (71275159573752649 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 71275159573752649 ≤ (80996312094000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G005082F03LogValue.lo = N3.frac (218917793363) (68719476736) := by simp only [q11EdgeS005G005082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G005082F03LogValue.hi = N3.frac (3502684693843) (1099511627776) := by simp only [q11EdgeS005G005082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (218917793363 : Int) * (137438953472 : Int) = (218917793363 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F03LogValue.lo) = N3.frac (218917793363) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3502684693843 : Int) * (2199023255552 : Int) = (3502684693843 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F03LogValue.hi) = N3.frac (3502684693843) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G005082F03AtanValue.lo = N3.frac (735356817571) (549755813888) := by simp only [q11EdgeS005G005082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G005082F03AtanValue.hi = N3.frac (183839204393) (137438953472) := by simp only [q11EdgeS005G005082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((218917793363 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (81478839891 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F03LogValue.lo) - (1 : Rat)) = N3.frac (81478839891) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (48979916701831828391738736640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1705107647700783118101 : Int) * (81478839891 : Int) * (48979916701831828391738736640000 : Int) = (138930193023931741955067122966991 : Int) * 356375797868763245000 * 137438953472 := by decide +kernel
  have hBridge47 : (q11EdgeS005G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F03LogValue.lo) - (1 : Rat))) = N3.frac (138930193023931741955067122966991) (48979916701831828391738736640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (8273634578012133174280192 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (80996312094000000 : Int) * (735356817571 : Int) * (8273634578012133174280192 : Int) = (12576264842996482053140625 : Int) * 71275159573752649 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G005082Y * q11EdgeS005G005082F03AtanValue.lo) = N3.frac (12576264842996482053140625) (8273634578012133174280192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (48979916701831828391738736640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (8273634578012133174280192 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (48979916701831828391738736640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((138930193023931741955067122966991 : Int) * 8273634578012133174280192 + (12576264842996482053140625 : Int) * 48979916701831828391738736640000) * (48979916701831828391738736640000 : Int) = (213381680894470915709659622966991 : Int) * 48979916701831828391738736640000 * 8273634578012133174280192 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082F03AtanValue.lo)) = N3.frac (213381680894470915709659622966991) (48979916701831828391738736640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3502684693843 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1303661438291 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F03LogValue.hi) - (1 : Rat)) = N3.frac (1303661438291) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1705107647700783118101 : Int) * (1303661438291 : Int) * (783678667229309254267819786240000 : Int) = (2222883088442586638950601376605391 : Int) * 356375797868763245000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F03LogValue.hi) - (1 : Rat))) = N3.frac (2222883088442586638950601376605391) (783678667229309254267819786240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (76531119846612231862091776 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (80996312094000000 : Int) * (183839204393 : Int) * (76531119846612231862091776 : Int) = (116330449797875654913609375 : Int) * 71275159573752649 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G005082Y * q11EdgeS005G005082F03AtanValue.hi) = N3.frac (116330449797875654913609375) (76531119846612231862091776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (76531119846612231862091776 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((2222883088442586638950601376605391 : Int) * 76531119846612231862091776 + (116330449797875654913609375 : Int) * 783678667229309254267819786240000) * (783678667229309254267819786240000 : Int) = (3414106894372833345265961376605391 : Int) * 783678667229309254267819786240000 * 76531119846612231862091776 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082F03AtanValue.hi)) = N3.frac (3414106894372833345265961376605391) (783678667229309254267819786240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (48979916701831828391738736640000 : Nat) := by decide +kernel
  have hInt79 : (4790037531629 : Int) * 48979916701831828391738736640000 ≤ (213381680894470915709659622966991 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (213381680894470915709659622966991 : Int) * 1099511627776 < ((4790037531629 : Int)+1) * 48979916701831828391738736640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082F03AtanValue.lo))) = N3.frac (4790037531629) 1099511627776 := root129_rdn_cert (4790037531629 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (783678667229309254267819786240000 : Nat) := by decide +kernel
  have hInt83 : ((4790037531716 : Int)-1) * 783678667229309254267819786240000 < (3414106894372833345265961376605391 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (3414106894372833345265961376605391 : Int) * 1099511627776 ≤ (4790037531716 : Int) * 783678667229309254267819786240000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082F03AtanValue.hi))) = N3.frac (4790037531716) 1099511627776 := root129_rup_cert (4790037531716 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G005082F03.g.lo = N3.frac (4790037531629) (1099511627776) := by simp only [q11EdgeS005G005082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (4790037531629 : Int) * 1099511627776 = (4790037531629 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082F03AtanValue.lo))) = q11EdgeS005G005082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G005082F03.g.hi = N3.frac (1197509382929) (274877906944) := by simp only [q11EdgeS005G005082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4790037531716 : Int) * 274877906944 = (1197509382929 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082F03AtanValue.hi))) = q11EdgeS005G005082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G005082F03.l.lo = N3.frac (218917793363) (137438953472) := by simp only [q11EdgeS005G005082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (218917793363 : Int) * 137438953472 = (218917793363 : Int) * 137438953472 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F03LogValue.lo) = q11EdgeS005G005082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G005082F03.l.hi = N3.frac (3502684693843) (2199023255552) := by simp only [q11EdgeS005G005082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3502684693843 : Int) * 2199023255552 = (3502684693843 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F03LogValue.hi) = q11EdgeS005G005082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G005082F03.a.lo = N3.frac (735356817571) (549755813888) := by simp only [q11EdgeS005G005082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (735356817571 : Int) * 549755813888 = (735356817571 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G005082F03AtanValue.lo = q11EdgeS005G005082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G005082F03.a.hi = N3.frac (183839204393) (137438953472) := by simp only [q11EdgeS005G005082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (183839204393 : Int) * 137438953472 = (183839204393 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G005082F03AtanValue.hi = q11EdgeS005G005082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G005082F03_exact : edge (q11EdgeS005G005082X + frequencyEdge 3) q11EdgeS005G005082Y = q11EdgeS005G005082F03 := by
  rw [q11EdgeS005G005082F03U_exact]
  exact q11EdgeS005G005082F03AtU_exact

end Li2Lean.P0.Q11Data
end
