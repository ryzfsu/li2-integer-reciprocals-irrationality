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

def q11EdgeS005G005082P02U : Rat := ((279604456225730138101 : Rat) / 356375797868763245000)
def q11EdgeS005G005082P02LogArgument : Rat := ((242188716262002507604924051359096531886201 : Rat) / 127003709306597597437112105862930025000000)
def q11EdgeS005G005082P02AtanArgument : Rat := ((279604456225730138101 : Rat) / 404981560470000000000)
theorem q11EdgeS005G005082P02U_exact : q11EdgeS005G005082X - pinnedEdge 2 = q11EdgeS005G005082P02U := by
  have hBridge1 : q11EdgeS005G005082X = N3.frac (457792355160111760601) (356375797868763245000) := by simp only [q11EdgeS005G005082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((457792355160111760601 : Int) * 32 - (16 : Int) * 356375797868763245000) * (356375797868763245000 : Int) = (279604456225730138101 : Int) * 356375797868763245000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G005082X - pinnedEdge 2) = N3.frac (279604456225730138101) (356375797868763245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G005082P02U = N3.frac (279604456225730138101) (356375797868763245000) := by simp only [q11EdgeS005G005082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (279604456225730138101 : Int) * 356375797868763245000 = (279604456225730138101 : Int) * 356375797868763245000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G005082X - pinnedEdge 2) = q11EdgeS005G005082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G005082P02LogArgument_exact : q11EdgeS005G005082P02U ^ 2 + q11EdgeS005G005082Y ^ 2 = q11EdgeS005G005082P02LogArgument := by
  have hBridge1 : q11EdgeS005G005082P02U = N3.frac (279604456225730138101) (356375797868763245000) := by simp only [q11EdgeS005G005082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (279604456225730138101 : Int) * (279604456225730138101 : Int) * (127003709306597597437112105862930025000000 : Int) = (78178651941286240984024051359096531886201 : Int) * 356375797868763245000 * 356375797868763245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P02U * q11EdgeS005G005082P02U) = N3.frac (78178651941286240984024051359096531886201) (127003709306597597437112105862930025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P02U ^ 2) = (q11EdgeS005G005082P02U * q11EdgeS005G005082P02U) := pow_two q11EdgeS005G005082P02U
  have hBridge8 : (q11EdgeS005G005082P02U ^ 2) = N3.frac (78178651941286240984024051359096531886201) (127003709306597597437112105862930025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((78178651941286240984024051359096531886201 : Int) * 5080148372263903897484484234517201 + (6560402572828650664836000000000000 : Int) * 127003709306597597437112105862930025000000) * (127003709306597597437112105862930025000000 : Int) = (242188716262002507604924051359096531886201 : Int) * 127003709306597597437112105862930025000000 * 5080148372263903897484484234517201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G005082P02U ^ 2) + (q11EdgeS005G005082Y ^ 2)) = N3.frac (242188716262002507604924051359096531886201) (127003709306597597437112105862930025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G005082P02LogArgument = N3.frac (242188716262002507604924051359096531886201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (242188716262002507604924051359096531886201 : Int) * 127003709306597597437112105862930025000000 = (242188716262002507604924051359096531886201 : Int) * 127003709306597597437112105862930025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G005082P02U ^ 2) + (q11EdgeS005G005082Y ^ 2)) = q11EdgeS005G005082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G005082P02AtanArgument_exact : q11EdgeS005G005082P02U / q11EdgeS005G005082Y = q11EdgeS005G005082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G005082P02U = N3.frac (279604456225730138101) (356375797868763245000) := by simp only [q11EdgeS005G005082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082Y = N3.frac (80996312094000000) (71275159573752649) := by simp only [q11EdgeS005G005082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (80996312094000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (279604456225730138101 : Int) * 71275159573752649 * (404981560470000000000 : Int) = (279604456225730138101 : Int) * 356375797868763245000 * (80996312094000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P02U / q11EdgeS005G005082Y) = N3.frac (279604456225730138101) (404981560470000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G005082P02AtanArgument = N3.frac (279604456225730138101) (404981560470000000000) := by simp only [q11EdgeS005G005082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (279604456225730138101 : Int) * 404981560470000000000 = (279604456225730138101 : Int) * 404981560470000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G005082P02U / q11EdgeS005G005082Y) = q11EdgeS005G005082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G005082P02LogK : Int := 1
def q11EdgeS005G005082P02LogDown : Rat := ((524176244733 : Rat) / 549755813888)
def q11EdgeS005G005082P02LogUp : Rat := ((1048352489467 : Rat) / 1099511627776)
def q11EdgeS005G005082P02LogY : Rat := ((-25579569155 : Rat) / 1073932058621)
theorem q11EdgeS005G005082P02LogK_exact : logRed q11EdgeS005G005082P02LogArgument = q11EdgeS005G005082P02LogK := by
  have hBridge1 : q11EdgeS005G005082P02LogArgument = N3.frac (242188716262002507604924051359096531886201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (127003709306597597437112105862930025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-4547579127175117931002838937265159446199 : Int) * 242188716262002507604924051359096531886201 + (8671969952087104017986691992284066213682 : Int) * 127003709306597597437112105862930025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G005082P02LogArgument.num = (242188716262002507604924051359096531886201 : Int) ∧ q11EdgeS005G005082P02LogArgument.den = (127003709306597597437112105862930025000000 : Nat) := N3.canonical hInt2 (-4547579127175117931002838937265159446199) (8671969952087104017986691992284066213682) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 242188716262002507604924051359096531886201 := by decide +kernel
  have hInt6 : (242188716262002507604924051359096531886201 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 242188716262002507604924051359096531886201 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 127003709306597597437112105862930025000000 := by decide +kernel
  have hInt9 : (127003709306597597437112105862930025000000 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 127003709306597597437112105862930025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (254007418613195194874224211725860050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (242188716262002507604924051359096531886201 : Int) * 1 * (254007418613195194874224211725860050000000 : Int) = (242188716262002507604924051359096531886201 : Int) * 127003709306597597437112105862930025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082P02LogArgument / pow2z (1 : Int)) = N3.frac (242188716262002507604924051359096531886201) (254007418613195194874224211725860050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (254007418613195194874224211725860050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (242188716262002507604924051359096531886201 : Int) * 3 ≤ (4 : Int) * 254007418613195194874224211725860050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G005082P02LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (254007418613195194874224211725860050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 254007418613195194874224211725860050000000 ≤ (242188716262002507604924051359096531886201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G005082P02LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G005082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G005082P02LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 242188716262002507604924051359096531886201 : Int) - (Nat.log2 127003709306597597437112105862930025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G005082P02LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G005082P02LogDown_exact : rdn (q11EdgeS005G005082P02LogArgument / pow2z q11EdgeS005G005082P02LogK) = q11EdgeS005G005082P02LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G005082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G005082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G005082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P02LogArgument = N3.frac (242188716262002507604924051359096531886201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (254007418613195194874224211725860050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (242188716262002507604924051359096531886201 : Int) * 1 * (254007418613195194874224211725860050000000 : Int) = (242188716262002507604924051359096531886201 : Int) * 127003709306597597437112105862930025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P02LogArgument / pow2z q11EdgeS005G005082P02LogK) = N3.frac (242188716262002507604924051359096531886201) (254007418613195194874224211725860050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (254007418613195194874224211725860050000000 : Nat) := by decide +kernel
  have hInt17 : (1048352489466 : Int) * 254007418613195194874224211725860050000000 ≤ (242188716262002507604924051359096531886201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (242188716262002507604924051359096531886201 : Int) * 1099511627776 < ((1048352489466 : Int)+1) * 254007418613195194874224211725860050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G005082P02LogArgument / pow2z q11EdgeS005G005082P02LogK)) = N3.frac (1048352489466) 1099511627776 := root129_rdn_cert (1048352489466 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G005082P02LogDown = N3.frac (524176244733) (549755813888) := by simp only [q11EdgeS005G005082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1048352489466 : Int) * 549755813888 = (524176244733 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G005082P02LogArgument / pow2z q11EdgeS005G005082P02LogK)) = q11EdgeS005G005082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G005082P02LogUp_exact : rup (q11EdgeS005G005082P02LogArgument / pow2z q11EdgeS005G005082P02LogK) = q11EdgeS005G005082P02LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G005082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G005082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G005082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P02LogArgument = N3.frac (242188716262002507604924051359096531886201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (254007418613195194874224211725860050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (242188716262002507604924051359096531886201 : Int) * 1 * (254007418613195194874224211725860050000000 : Int) = (242188716262002507604924051359096531886201 : Int) * 127003709306597597437112105862930025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P02LogArgument / pow2z q11EdgeS005G005082P02LogK) = N3.frac (242188716262002507604924051359096531886201) (254007418613195194874224211725860050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (254007418613195194874224211725860050000000 : Nat) := by decide +kernel
  have hInt17 : ((1048352489467 : Int)-1) * 254007418613195194874224211725860050000000 < (242188716262002507604924051359096531886201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (242188716262002507604924051359096531886201 : Int) * 1099511627776 ≤ (1048352489467 : Int) * 254007418613195194874224211725860050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G005082P02LogArgument / pow2z q11EdgeS005G005082P02LogK)) = N3.frac (1048352489467) 1099511627776 := root129_rup_cert (1048352489467 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G005082P02LogUp = N3.frac (1048352489467) (1099511627776) := by simp only [q11EdgeS005G005082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1048352489467 : Int) * 1099511627776 = (1048352489467 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G005082P02LogArgument / pow2z q11EdgeS005G005082P02LogK)) = q11EdgeS005G005082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G005082P02LogY_exact : logCoordinate q11EdgeS005G005082P02LogDown = q11EdgeS005G005082P02LogY := by
  have hBridge1 : q11EdgeS005G005082P02LogDown = N3.frac (524176244733) (549755813888) := by simp only [q11EdgeS005G005082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((524176244733 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-25579569155 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G005082P02LogDown - (1 : Rat)) = N3.frac (-25579569155) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((524176244733 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1073932058621 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G005082P02LogDown + (1 : Rat)) = N3.frac (1073932058621) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1073932058621 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1073932058621 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-25579569155 : Int) * 549755813888 * (1073932058621 : Int) = (-25579569155 : Int) * 549755813888 * (1073932058621 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G005082P02LogDown - (1 : Rat)) / (q11EdgeS005G005082P02LogDown + (1 : Rat))) = N3.frac (-25579569155) (1073932058621) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G005082P02LogDown = ((q11EdgeS005G005082P02LogDown - (1 : Rat)) / (q11EdgeS005G005082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G005082P02LogDown = N3.frac (-25579569155) (1073932058621) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G005082P02LogY = N3.frac (-25579569155) (1073932058621) := by simp only [q11EdgeS005G005082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1073932058621 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1073932058621 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-25579569155 : Int) * 1073932058621 = (-25579569155 : Int) * 1073932058621 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G005082P02LogDown = q11EdgeS005G005082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G005082P02LogH0 : Rat := ((202062356424529936417652074018629886205413085256195661723922475952314358838487386619147256637413004997852373691727128038724 : Rat) / 202024138885933106162446589704175520253986369273270680193638703237824882931221095520871938818998650265863366256429666775899)
def q11EdgeS005G005082P02LogH1 : Rat := ((58408528134044047250761062505578165485270585375267607946174529757230940536390127852013533888824033 : Rat) / 175165934495290601132587808168113703582338253058845530216374466300048777962722711782656699836655939)
def q11EdgeS005G005082P02LogH2 : Rat := ((151939981391868006505757053787082611002110031263779370716530247939519161504 : Rat) / 759392040397032356453835800811912496809169070954013493672351626300593471895)
def q11EdgeS005G005082P02LogH3 : Rat := ((131744988279276790907359469058486992226214096751519 : Rat) / 921807977963227819933682144914507277059327805086533)
def q11EdgeS005G005082P02LogH4 : Rat := ((12692519561096727631364276 : Rat) / 114179676586859959061742459)
def q11EdgeS005G005082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G005082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G005082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G005082P02LogP1 : Rat := ((654314358155427414025 : Rat) / 1153330066533938980421641)
def q11EdgeS005G005082P02LogP2 : Rat := ((428127279288348941270893822930498766700625 : Rat) / 1330170242371180115344418679530313531110141132881)
def q11EdgeS005G005082P02LogP3 : Rat := ((280129825956385450280991614090516603051944895685479925101265625 : Rat) / 1534125334135418901926941011741237367291250648391946451863336618789077721)
def q11EdgeS005G005082P02LogP4 : Rat := ((183292967270843936340822260550329861205073912960512984997715226908884152348375390625 : Rat) / 1769352873689804051844321294627411147296345990493389194104792588889381595583057694774310099360161)
def q11EdgeS005G005082P02LogP5 : Rat := ((119931220234226014236914221408903534822119587389147741629884135357339356892015394157608211624792978515625 : Rat) / 2040647867534677840024713027314904244989761305790612931248875790281059423547687833544160998171703538039023901580097644201)
def q11EdgeS005G005082P02LogP6 : Rat := ((78472719390354803554193892872462983000397990549838686568902746470924331711896253500434881689212692232305481070410976806640625 : Rat) / 2353540540836110692315501525470745863400813713049320596996755286451351116064246782227220817541046475001955786378014393960393648597218805778553841)
theorem q11EdgeS005G005082P02LogH6_exact : hsum (q11EdgeS005G005082P02LogY ^ 2) 6 0 = q11EdgeS005G005082P02LogH6 := by
  have hBridge1 : q11EdgeS005G005082P02LogY = N3.frac (-25579569155) (1073932058621) := by simp only [q11EdgeS005G005082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1073932058621 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1073932058621 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1153330066533938980421641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25579569155 : Int) * (-25579569155 : Int) * (1153330066533938980421641 : Int) = (654314358155427414025 : Int) * 1073932058621 * 1073932058621 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogY) = N3.frac (654314358155427414025) (1153330066533938980421641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P02LogY ^ 2) = (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogY) := pow_two q11EdgeS005G005082P02LogY
  have hBridge8 : (q11EdgeS005G005082P02LogY ^ 2) = N3.frac (654314358155427414025) (1153330066533938980421641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G005082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G005082P02LogH5_exact : hsum (q11EdgeS005G005082P02LogY ^ 2) 5 1 = q11EdgeS005G005082P02LogH5 := by
  have hBridge1 : q11EdgeS005G005082P02LogY = N3.frac (-25579569155) (1073932058621) := by simp only [q11EdgeS005G005082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1073932058621 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1073932058621 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1153330066533938980421641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25579569155 : Int) * (-25579569155 : Int) * (1153330066533938980421641 : Int) = (654314358155427414025 : Int) * 1073932058621 * 1073932058621 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogY) = N3.frac (654314358155427414025) (1153330066533938980421641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P02LogY ^ 2) = (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogY) := pow_two q11EdgeS005G005082P02LogY
  have hBridge8 : (q11EdgeS005G005082P02LogY ^ 2) = N3.frac (654314358155427414025) (1153330066533938980421641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1153330066533938980421641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (654314358155427414025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1153330066533938980421641 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P02LogY ^ 2) * q11EdgeS005G005082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G005082P02LogY ^ 2) * q11EdgeS005G005082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G005082P02LogY ^ 2) * q11EdgeS005G005082P02LogH6)) = q11EdgeS005G005082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P02LogY ^ 2) 5 0 q11EdgeS005G005082P02LogH6 q11EdgeS005G005082P02LogH5 q11EdgeS005G005082P02LogH6_exact hBridge32
theorem q11EdgeS005G005082P02LogH4_exact : hsum (q11EdgeS005G005082P02LogY ^ 2) 4 2 = q11EdgeS005G005082P02LogH4 := by
  have hBridge1 : q11EdgeS005G005082P02LogY = N3.frac (-25579569155) (1073932058621) := by simp only [q11EdgeS005G005082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1073932058621 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1073932058621 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1153330066533938980421641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25579569155 : Int) * (-25579569155 : Int) * (1153330066533938980421641 : Int) = (654314358155427414025 : Int) * 1073932058621 * 1073932058621 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogY) = N3.frac (654314358155427414025) (1153330066533938980421641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P02LogY ^ 2) = (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogY) := pow_two q11EdgeS005G005082P02LogY
  have hBridge8 : (q11EdgeS005G005082P02LogY ^ 2) = N3.frac (654314358155427414025) (1153330066533938980421641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P02LogH4 = N3.frac (12692519561096727631364276) (114179676586859959061742459) := by simp only [q11EdgeS005G005082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1153330066533938980421641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12686630731873328784638051 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (654314358155427414025 : Int) * (1 : Int) * (12686630731873328784638051 : Int) = (654314358155427414025 : Int) * 1153330066533938980421641 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P02LogY ^ 2) * q11EdgeS005G005082P02LogH5) = N3.frac (654314358155427414025) (12686630731873328784638051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12686630731873328784638051 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (114179676586859959061742459 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 12686630731873328784638051 + (654314358155427414025 : Int) * 9) * (114179676586859959061742459 : Int) = (12692519561096727631364276 : Int) * 9 * 12686630731873328784638051 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G005082P02LogY ^ 2) * q11EdgeS005G005082P02LogH5)) = N3.frac (12692519561096727631364276) (114179676586859959061742459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (114179676586859959061742459 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (114179676586859959061742459 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12692519561096727631364276 : Int) * 114179676586859959061742459 = (12692519561096727631364276 : Int) * 114179676586859959061742459 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G005082P02LogY ^ 2) * q11EdgeS005G005082P02LogH5)) = q11EdgeS005G005082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P02LogY ^ 2) 4 1 q11EdgeS005G005082P02LogH5 q11EdgeS005G005082P02LogH4 q11EdgeS005G005082P02LogH5_exact hBridge32
theorem q11EdgeS005G005082P02LogH3_exact : hsum (q11EdgeS005G005082P02LogY ^ 2) 3 3 = q11EdgeS005G005082P02LogH3 := by
  have hBridge1 : q11EdgeS005G005082P02LogY = N3.frac (-25579569155) (1073932058621) := by simp only [q11EdgeS005G005082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1073932058621 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1073932058621 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1153330066533938980421641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25579569155 : Int) * (-25579569155 : Int) * (1153330066533938980421641 : Int) = (654314358155427414025 : Int) * 1073932058621 * 1073932058621 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogY) = N3.frac (654314358155427414025) (1153330066533938980421641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P02LogY ^ 2) = (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogY) := pow_two q11EdgeS005G005082P02LogY
  have hBridge8 : (q11EdgeS005G005082P02LogY ^ 2) = N3.frac (654314358155427414025) (1153330066533938980421641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P02LogH3 = N3.frac (131744988279276790907359469058486992226214096751519) (921807977963227819933682144914507277059327805086533) := by simp only [q11EdgeS005G005082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P02LogH4 = N3.frac (12692519561096727631364276) (114179676586859959061742459) := by simp only [q11EdgeS005G005082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1153330066533938980421641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (114179676586859959061742459 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (131686853994746831419097449273501039579903972155219 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (654314358155427414025 : Int) * (12692519561096727631364276 : Int) * (131686853994746831419097449273501039579903972155219 : Int) = (8304897789994212608859969283707520901446370900 : Int) * 1153330066533938980421641 * 114179676586859959061742459 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P02LogY ^ 2) * q11EdgeS005G005082P02LogH4) = N3.frac (8304897789994212608859969283707520901446370900) (131686853994746831419097449273501039579903972155219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (131686853994746831419097449273501039579903972155219 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (921807977963227819933682144914507277059327805086533 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 131686853994746831419097449273501039579903972155219 + (8304897789994212608859969283707520901446370900 : Int) * 7) * (921807977963227819933682144914507277059327805086533 : Int) = (131744988279276790907359469058486992226214096751519 : Int) * 7 * 131686853994746831419097449273501039579903972155219 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G005082P02LogY ^ 2) * q11EdgeS005G005082P02LogH4)) = N3.frac (131744988279276790907359469058486992226214096751519) (921807977963227819933682144914507277059327805086533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (921807977963227819933682144914507277059327805086533 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (921807977963227819933682144914507277059327805086533 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (131744988279276790907359469058486992226214096751519 : Int) * 921807977963227819933682144914507277059327805086533 = (131744988279276790907359469058486992226214096751519 : Int) * 921807977963227819933682144914507277059327805086533 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G005082P02LogY ^ 2) * q11EdgeS005G005082P02LogH4)) = q11EdgeS005G005082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P02LogY ^ 2) 3 2 q11EdgeS005G005082P02LogH4 q11EdgeS005G005082P02LogH3 q11EdgeS005G005082P02LogH4_exact hBridge32
theorem q11EdgeS005G005082P02LogH2_exact : hsum (q11EdgeS005G005082P02LogY ^ 2) 2 4 = q11EdgeS005G005082P02LogH2 := by
  have hBridge1 : q11EdgeS005G005082P02LogY = N3.frac (-25579569155) (1073932058621) := by simp only [q11EdgeS005G005082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1073932058621 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1073932058621 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1153330066533938980421641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25579569155 : Int) * (-25579569155 : Int) * (1153330066533938980421641 : Int) = (654314358155427414025 : Int) * 1073932058621 * 1073932058621 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogY) = N3.frac (654314358155427414025) (1153330066533938980421641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P02LogY ^ 2) = (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogY) := pow_two q11EdgeS005G005082P02LogY
  have hBridge8 : (q11EdgeS005G005082P02LogY ^ 2) = N3.frac (654314358155427414025) (1153330066533938980421641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P02LogH2 = N3.frac (151939981391868006505757053787082611002110031263779370716530247939519161504) (759392040397032356453835800811912496809169070954013493672351626300593471895) := by simp only [q11EdgeS005G005082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P02LogH3 = N3.frac (131744988279276790907359469058486992226214096751519) (921807977963227819933682144914507277059327805086533) := by simp only [q11EdgeS005G005082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1153330066533938980421641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (921807977963227819933682144914507277059327805086533 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (151878408079406471290767160162382499361833814190802698734470325260118694379 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (654314358155427414025 : Int) * (131744988279276790907359469058486992226214096751519 : Int) * (151878408079406471290767160162382499361833814190802698734470325260118694379 : Int) = (12314662492307042997978724940022328055243414595334396411984535880093425 : Int) * 1153330066533938980421641 * 921807977963227819933682144914507277059327805086533 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P02LogY ^ 2) * q11EdgeS005G005082P02LogH3) = N3.frac (12314662492307042997978724940022328055243414595334396411984535880093425) (151878408079406471290767160162382499361833814190802698734470325260118694379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (151878408079406471290767160162382499361833814190802698734470325260118694379 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (759392040397032356453835800811912496809169070954013493672351626300593471895 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 151878408079406471290767160162382499361833814190802698734470325260118694379 + (12314662492307042997978724940022328055243414595334396411984535880093425 : Int) * 5) * (759392040397032356453835800811912496809169070954013493672351626300593471895 : Int) = (151939981391868006505757053787082611002110031263779370716530247939519161504 : Int) * 5 * 151878408079406471290767160162382499361833814190802698734470325260118694379 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G005082P02LogY ^ 2) * q11EdgeS005G005082P02LogH3)) = N3.frac (151939981391868006505757053787082611002110031263779370716530247939519161504) (759392040397032356453835800811912496809169070954013493672351626300593471895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (759392040397032356453835800811912496809169070954013493672351626300593471895 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (759392040397032356453835800811912496809169070954013493672351626300593471895 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (151939981391868006505757053787082611002110031263779370716530247939519161504 : Int) * 759392040397032356453835800811912496809169070954013493672351626300593471895 = (151939981391868006505757053787082611002110031263779370716530247939519161504 : Int) * 759392040397032356453835800811912496809169070954013493672351626300593471895 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G005082P02LogY ^ 2) * q11EdgeS005G005082P02LogH3)) = q11EdgeS005G005082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P02LogY ^ 2) 2 3 q11EdgeS005G005082P02LogH3 q11EdgeS005G005082P02LogH2 q11EdgeS005G005082P02LogH3_exact hBridge32
theorem q11EdgeS005G005082P02LogH1_exact : hsum (q11EdgeS005G005082P02LogY ^ 2) 1 5 = q11EdgeS005G005082P02LogH1 := by
  have hBridge1 : q11EdgeS005G005082P02LogY = N3.frac (-25579569155) (1073932058621) := by simp only [q11EdgeS005G005082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1073932058621 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1073932058621 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1153330066533938980421641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25579569155 : Int) * (-25579569155 : Int) * (1153330066533938980421641 : Int) = (654314358155427414025 : Int) * 1073932058621 * 1073932058621 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogY) = N3.frac (654314358155427414025) (1153330066533938980421641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P02LogY ^ 2) = (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogY) := pow_two q11EdgeS005G005082P02LogY
  have hBridge8 : (q11EdgeS005G005082P02LogY ^ 2) = N3.frac (654314358155427414025) (1153330066533938980421641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P02LogH1 = N3.frac (58408528134044047250761062505578165485270585375267607946174529757230940536390127852013533888824033) (175165934495290601132587808168113703582338253058845530216374466300048777962722711782656699836655939) := by simp only [q11EdgeS005G005082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P02LogH2 = N3.frac (151939981391868006505757053787082611002110031263779370716530247939519161504) (759392040397032356453835800811912496809169070954013493672351626300593471895) := by simp only [q11EdgeS005G005082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1153330066533938980421641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (759392040397032356453835800811912496809169070954013493672351626300593471895 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (175165934495290601132587808168113703582338253058845530216374466300048777962722711782656699836655939 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (654314358155427414025 : Int) * (151939981391868006505757053787082611002110031263779370716530247939519161504 : Int) * (175165934495290601132587808168113703582338253058845530216374466300048777962722711782656699836655939 : Int) = (19883302280513539898459782873597624491167688985764540716374323881347882149223924461300609938720 : Int) * 1153330066533938980421641 * 759392040397032356453835800811912496809169070954013493672351626300593471895 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P02LogY ^ 2) * q11EdgeS005G005082P02LogH2) = N3.frac (19883302280513539898459782873597624491167688985764540716374323881347882149223924461300609938720) (175165934495290601132587808168113703582338253058845530216374466300048777962722711782656699836655939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (175165934495290601132587808168113703582338253058845530216374466300048777962722711782656699836655939 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (175165934495290601132587808168113703582338253058845530216374466300048777962722711782656699836655939 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 175165934495290601132587808168113703582338253058845530216374466300048777962722711782656699836655939 + (19883302280513539898459782873597624491167688985764540716374323881347882149223924461300609938720 : Int) * 3) * (175165934495290601132587808168113703582338253058845530216374466300048777962722711782656699836655939 : Int) = (58408528134044047250761062505578165485270585375267607946174529757230940536390127852013533888824033 : Int) * 3 * 175165934495290601132587808168113703582338253058845530216374466300048777962722711782656699836655939 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G005082P02LogY ^ 2) * q11EdgeS005G005082P02LogH2)) = N3.frac (58408528134044047250761062505578165485270585375267607946174529757230940536390127852013533888824033) (175165934495290601132587808168113703582338253058845530216374466300048777962722711782656699836655939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (175165934495290601132587808168113703582338253058845530216374466300048777962722711782656699836655939 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (175165934495290601132587808168113703582338253058845530216374466300048777962722711782656699836655939 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (58408528134044047250761062505578165485270585375267607946174529757230940536390127852013533888824033 : Int) * 175165934495290601132587808168113703582338253058845530216374466300048777962722711782656699836655939 = (58408528134044047250761062505578165485270585375267607946174529757230940536390127852013533888824033 : Int) * 175165934495290601132587808168113703582338253058845530216374466300048777962722711782656699836655939 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G005082P02LogY ^ 2) * q11EdgeS005G005082P02LogH2)) = q11EdgeS005G005082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P02LogY ^ 2) 1 4 q11EdgeS005G005082P02LogH2 q11EdgeS005G005082P02LogH1 q11EdgeS005G005082P02LogH2_exact hBridge32
theorem q11EdgeS005G005082P02LogH0_exact : hsum (q11EdgeS005G005082P02LogY ^ 2) 0 6 = q11EdgeS005G005082P02LogH0 := by
  have hBridge1 : q11EdgeS005G005082P02LogY = N3.frac (-25579569155) (1073932058621) := by simp only [q11EdgeS005G005082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1073932058621 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1073932058621 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1153330066533938980421641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-25579569155 : Int) * (-25579569155 : Int) * (1153330066533938980421641 : Int) = (654314358155427414025 : Int) * 1073932058621 * 1073932058621 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogY) = N3.frac (654314358155427414025) (1153330066533938980421641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P02LogY ^ 2) = (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogY) := pow_two q11EdgeS005G005082P02LogY
  have hBridge8 : (q11EdgeS005G005082P02LogY ^ 2) = N3.frac (654314358155427414025) (1153330066533938980421641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P02LogH0 = N3.frac (202062356424529936417652074018629886205413085256195661723922475952314358838487386619147256637413004997852373691727128038724) (202024138885933106162446589704175520253986369273270680193638703237824882931221095520871938818998650265863366256429666775899) := by simp only [q11EdgeS005G005082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P02LogH1 = N3.frac (58408528134044047250761062505578165485270585375267607946174529757230940536390127852013533888824033) (175165934495290601132587808168113703582338253058845530216374466300048777962722711782656699836655939) := by simp only [q11EdgeS005G005082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1153330066533938980421641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (175165934495290601132587808168113703582338253058845530216374466300048777962722711782656699836655939 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (202024138885933106162446589704175520253986369273270680193638703237824882931221095520871938818998650265863366256429666775899 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (654314358155427414025 : Int) * (58408528134044047250761062505578165485270585375267607946174529757230940536390127852013533888824033 : Int) * (202024138885933106162446589704175520253986369273270680193638703237824882931221095520871938818998650265863366256429666775899 : Int) = (38217538596830255205484314454365951426715982924981530283772714489475907266291098275317818414354731989007435297461262825 : Int) * 1153330066533938980421641 * 175165934495290601132587808168113703582338253058845530216374466300048777962722711782656699836655939 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P02LogY ^ 2) * q11EdgeS005G005082P02LogH1) = N3.frac (38217538596830255205484314454365951426715982924981530283772714489475907266291098275317818414354731989007435297461262825) (202024138885933106162446589704175520253986369273270680193638703237824882931221095520871938818998650265863366256429666775899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (202024138885933106162446589704175520253986369273270680193638703237824882931221095520871938818998650265863366256429666775899 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (202024138885933106162446589704175520253986369273270680193638703237824882931221095520871938818998650265863366256429666775899 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 202024138885933106162446589704175520253986369273270680193638703237824882931221095520871938818998650265863366256429666775899 + (38217538596830255205484314454365951426715982924981530283772714489475907266291098275317818414354731989007435297461262825 : Int) * 1) * (202024138885933106162446589704175520253986369273270680193638703237824882931221095520871938818998650265863366256429666775899 : Int) = (202062356424529936417652074018629886205413085256195661723922475952314358838487386619147256637413004997852373691727128038724 : Int) * 1 * 202024138885933106162446589704175520253986369273270680193638703237824882931221095520871938818998650265863366256429666775899 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G005082P02LogY ^ 2) * q11EdgeS005G005082P02LogH1)) = N3.frac (202062356424529936417652074018629886205413085256195661723922475952314358838487386619147256637413004997852373691727128038724) (202024138885933106162446589704175520253986369273270680193638703237824882931221095520871938818998650265863366256429666775899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (202024138885933106162446589704175520253986369273270680193638703237824882931221095520871938818998650265863366256429666775899 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (202024138885933106162446589704175520253986369273270680193638703237824882931221095520871938818998650265863366256429666775899 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (202062356424529936417652074018629886205413085256195661723922475952314358838487386619147256637413004997852373691727128038724 : Int) * 202024138885933106162446589704175520253986369273270680193638703237824882931221095520871938818998650265863366256429666775899 = (202062356424529936417652074018629886205413085256195661723922475952314358838487386619147256637413004997852373691727128038724 : Int) * 202024138885933106162446589704175520253986369273270680193638703237824882931221095520871938818998650265863366256429666775899 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G005082P02LogY ^ 2) * q11EdgeS005G005082P02LogH1)) = q11EdgeS005G005082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P02LogY ^ 2) 0 5 q11EdgeS005G005082P02LogH1 q11EdgeS005G005082P02LogH0 q11EdgeS005G005082P02LogH1_exact hBridge32
theorem q11EdgeS005G005082P02LogP0_exact : (q11EdgeS005G005082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G005082P02LogP0 := by
  have hBridge1 : q11EdgeS005G005082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G005082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G005082P02LogP1_exact : (q11EdgeS005G005082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G005082P02LogP1 := by
  have hBridge1 : q11EdgeS005G005082P02LogP1 = N3.frac (654314358155427414025) (1153330066533938980421641) := by simp only [q11EdgeS005G005082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P02LogY = N3.frac (-25579569155) (1073932058621) := by simp only [q11EdgeS005G005082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1073932058621 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1073932058621 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1153330066533938980421641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25579569155 : Int) * (-25579569155 : Int) * (1153330066533938980421641 : Int) = (654314358155427414025 : Int) * 1073932058621 * 1073932058621 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogY) = N3.frac (654314358155427414025) (1153330066533938980421641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P02LogY ^ 2) = (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogY) := pow_two q11EdgeS005G005082P02LogY
  have hBridge10 : (q11EdgeS005G005082P02LogY ^ 2) = N3.frac (654314358155427414025) (1153330066533938980421641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1153330066533938980421641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1153330066533938980421641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (654314358155427414025 : Int) * (1153330066533938980421641 : Int) = (654314358155427414025 : Int) * 1 * 1153330066533938980421641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P02LogP0 * (q11EdgeS005G005082P02LogY ^ 2)) = N3.frac (654314358155427414025) (1153330066533938980421641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1153330066533938980421641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1153330066533938980421641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (654314358155427414025 : Int) * 1153330066533938980421641 = (654314358155427414025 : Int) * 1153330066533938980421641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P02LogP0 * (q11EdgeS005G005082P02LogY ^ 2)) = q11EdgeS005G005082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P02LogY ^ 2) 0 q11EdgeS005G005082P02LogP0 q11EdgeS005G005082P02LogP1 q11EdgeS005G005082P02LogP0_exact hBridge19
theorem q11EdgeS005G005082P02LogP2_exact : (q11EdgeS005G005082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G005082P02LogP2 := by
  have hBridge1 : q11EdgeS005G005082P02LogP2 = N3.frac (428127279288348941270893822930498766700625) (1330170242371180115344418679530313531110141132881) := by simp only [q11EdgeS005G005082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P02LogP1 = N3.frac (654314358155427414025) (1153330066533938980421641) := by simp only [q11EdgeS005G005082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P02LogY = N3.frac (-25579569155) (1073932058621) := by simp only [q11EdgeS005G005082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1073932058621 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1073932058621 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1153330066533938980421641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25579569155 : Int) * (-25579569155 : Int) * (1153330066533938980421641 : Int) = (654314358155427414025 : Int) * 1073932058621 * 1073932058621 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogY) = N3.frac (654314358155427414025) (1153330066533938980421641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P02LogY ^ 2) = (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogY) := pow_two q11EdgeS005G005082P02LogY
  have hBridge10 : (q11EdgeS005G005082P02LogY ^ 2) = N3.frac (654314358155427414025) (1153330066533938980421641) := hBridge9.trans hBridge8
  have hInt11 : (1153330066533938980421641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1153330066533938980421641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1330170242371180115344418679530313531110141132881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (654314358155427414025 : Int) * (654314358155427414025 : Int) * (1330170242371180115344418679530313531110141132881 : Int) = (428127279288348941270893822930498766700625 : Int) * 1153330066533938980421641 * 1153330066533938980421641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P02LogP1 * (q11EdgeS005G005082P02LogY ^ 2)) = N3.frac (428127279288348941270893822930498766700625) (1330170242371180115344418679530313531110141132881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1330170242371180115344418679530313531110141132881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1330170242371180115344418679530313531110141132881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (428127279288348941270893822930498766700625 : Int) * 1330170242371180115344418679530313531110141132881 = (428127279288348941270893822930498766700625 : Int) * 1330170242371180115344418679530313531110141132881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P02LogP1 * (q11EdgeS005G005082P02LogY ^ 2)) = q11EdgeS005G005082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P02LogY ^ 2) 1 q11EdgeS005G005082P02LogP1 q11EdgeS005G005082P02LogP2 q11EdgeS005G005082P02LogP1_exact hBridge19
theorem q11EdgeS005G005082P02LogP3_exact : (q11EdgeS005G005082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G005082P02LogP3 := by
  have hBridge1 : q11EdgeS005G005082P02LogP3 = N3.frac (280129825956385450280991614090516603051944895685479925101265625) (1534125334135418901926941011741237367291250648391946451863336618789077721) := by simp only [q11EdgeS005G005082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P02LogP2 = N3.frac (428127279288348941270893822930498766700625) (1330170242371180115344418679530313531110141132881) := by simp only [q11EdgeS005G005082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P02LogY = N3.frac (-25579569155) (1073932058621) := by simp only [q11EdgeS005G005082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1073932058621 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1073932058621 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1153330066533938980421641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25579569155 : Int) * (-25579569155 : Int) * (1153330066533938980421641 : Int) = (654314358155427414025 : Int) * 1073932058621 * 1073932058621 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogY) = N3.frac (654314358155427414025) (1153330066533938980421641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P02LogY ^ 2) = (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogY) := pow_two q11EdgeS005G005082P02LogY
  have hBridge10 : (q11EdgeS005G005082P02LogY ^ 2) = N3.frac (654314358155427414025) (1153330066533938980421641) := hBridge9.trans hBridge8
  have hInt11 : (1330170242371180115344418679530313531110141132881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1153330066533938980421641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1534125334135418901926941011741237367291250648391946451863336618789077721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (428127279288348941270893822930498766700625 : Int) * (654314358155427414025 : Int) * (1534125334135418901926941011741237367291250648391946451863336618789077721 : Int) = (280129825956385450280991614090516603051944895685479925101265625 : Int) * 1330170242371180115344418679530313531110141132881 * 1153330066533938980421641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P02LogP2 * (q11EdgeS005G005082P02LogY ^ 2)) = N3.frac (280129825956385450280991614090516603051944895685479925101265625) (1534125334135418901926941011741237367291250648391946451863336618789077721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1534125334135418901926941011741237367291250648391946451863336618789077721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1534125334135418901926941011741237367291250648391946451863336618789077721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (280129825956385450280991614090516603051944895685479925101265625 : Int) * 1534125334135418901926941011741237367291250648391946451863336618789077721 = (280129825956385450280991614090516603051944895685479925101265625 : Int) * 1534125334135418901926941011741237367291250648391946451863336618789077721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P02LogP2 * (q11EdgeS005G005082P02LogY ^ 2)) = q11EdgeS005G005082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P02LogY ^ 2) 2 q11EdgeS005G005082P02LogP2 q11EdgeS005G005082P02LogP3 q11EdgeS005G005082P02LogP2_exact hBridge19
theorem q11EdgeS005G005082P02LogP4_exact : (q11EdgeS005G005082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G005082P02LogP4 := by
  have hBridge1 : q11EdgeS005G005082P02LogP4 = N3.frac (183292967270843936340822260550329861205073912960512984997715226908884152348375390625) (1769352873689804051844321294627411147296345990493389194104792588889381595583057694774310099360161) := by simp only [q11EdgeS005G005082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P02LogP3 = N3.frac (280129825956385450280991614090516603051944895685479925101265625) (1534125334135418901926941011741237367291250648391946451863336618789077721) := by simp only [q11EdgeS005G005082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P02LogY = N3.frac (-25579569155) (1073932058621) := by simp only [q11EdgeS005G005082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1073932058621 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1073932058621 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1153330066533938980421641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25579569155 : Int) * (-25579569155 : Int) * (1153330066533938980421641 : Int) = (654314358155427414025 : Int) * 1073932058621 * 1073932058621 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogY) = N3.frac (654314358155427414025) (1153330066533938980421641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P02LogY ^ 2) = (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogY) := pow_two q11EdgeS005G005082P02LogY
  have hBridge10 : (q11EdgeS005G005082P02LogY ^ 2) = N3.frac (654314358155427414025) (1153330066533938980421641) := hBridge9.trans hBridge8
  have hInt11 : (1534125334135418901926941011741237367291250648391946451863336618789077721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1153330066533938980421641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1769352873689804051844321294627411147296345990493389194104792588889381595583057694774310099360161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (280129825956385450280991614090516603051944895685479925101265625 : Int) * (654314358155427414025 : Int) * (1769352873689804051844321294627411147296345990493389194104792588889381595583057694774310099360161 : Int) = (183292967270843936340822260550329861205073912960512984997715226908884152348375390625 : Int) * 1534125334135418901926941011741237367291250648391946451863336618789077721 * 1153330066533938980421641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P02LogP3 * (q11EdgeS005G005082P02LogY ^ 2)) = N3.frac (183292967270843936340822260550329861205073912960512984997715226908884152348375390625) (1769352873689804051844321294627411147296345990493389194104792588889381595583057694774310099360161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1769352873689804051844321294627411147296345990493389194104792588889381595583057694774310099360161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1769352873689804051844321294627411147296345990493389194104792588889381595583057694774310099360161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (183292967270843936340822260550329861205073912960512984997715226908884152348375390625 : Int) * 1769352873689804051844321294627411147296345990493389194104792588889381595583057694774310099360161 = (183292967270843936340822260550329861205073912960512984997715226908884152348375390625 : Int) * 1769352873689804051844321294627411147296345990493389194104792588889381595583057694774310099360161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P02LogP3 * (q11EdgeS005G005082P02LogY ^ 2)) = q11EdgeS005G005082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P02LogY ^ 2) 3 q11EdgeS005G005082P02LogP3 q11EdgeS005G005082P02LogP4 q11EdgeS005G005082P02LogP3_exact hBridge19
theorem q11EdgeS005G005082P02LogP5_exact : (q11EdgeS005G005082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G005082P02LogP5 := by
  have hBridge1 : q11EdgeS005G005082P02LogP5 = N3.frac (119931220234226014236914221408903534822119587389147741629884135357339356892015394157608211624792978515625) (2040647867534677840024713027314904244989761305790612931248875790281059423547687833544160998171703538039023901580097644201) := by simp only [q11EdgeS005G005082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P02LogP4 = N3.frac (183292967270843936340822260550329861205073912960512984997715226908884152348375390625) (1769352873689804051844321294627411147296345990493389194104792588889381595583057694774310099360161) := by simp only [q11EdgeS005G005082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P02LogY = N3.frac (-25579569155) (1073932058621) := by simp only [q11EdgeS005G005082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1073932058621 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1073932058621 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1153330066533938980421641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25579569155 : Int) * (-25579569155 : Int) * (1153330066533938980421641 : Int) = (654314358155427414025 : Int) * 1073932058621 * 1073932058621 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogY) = N3.frac (654314358155427414025) (1153330066533938980421641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P02LogY ^ 2) = (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogY) := pow_two q11EdgeS005G005082P02LogY
  have hBridge10 : (q11EdgeS005G005082P02LogY ^ 2) = N3.frac (654314358155427414025) (1153330066533938980421641) := hBridge9.trans hBridge8
  have hInt11 : (1769352873689804051844321294627411147296345990493389194104792588889381595583057694774310099360161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1153330066533938980421641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2040647867534677840024713027314904244989761305790612931248875790281059423547687833544160998171703538039023901580097644201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (183292967270843936340822260550329861205073912960512984997715226908884152348375390625 : Int) * (654314358155427414025 : Int) * (2040647867534677840024713027314904244989761305790612931248875790281059423547687833544160998171703538039023901580097644201 : Int) = (119931220234226014236914221408903534822119587389147741629884135357339356892015394157608211624792978515625 : Int) * 1769352873689804051844321294627411147296345990493389194104792588889381595583057694774310099360161 * 1153330066533938980421641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P02LogP4 * (q11EdgeS005G005082P02LogY ^ 2)) = N3.frac (119931220234226014236914221408903534822119587389147741629884135357339356892015394157608211624792978515625) (2040647867534677840024713027314904244989761305790612931248875790281059423547687833544160998171703538039023901580097644201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2040647867534677840024713027314904244989761305790612931248875790281059423547687833544160998171703538039023901580097644201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2040647867534677840024713027314904244989761305790612931248875790281059423547687833544160998171703538039023901580097644201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (119931220234226014236914221408903534822119587389147741629884135357339356892015394157608211624792978515625 : Int) * 2040647867534677840024713027314904244989761305790612931248875790281059423547687833544160998171703538039023901580097644201 = (119931220234226014236914221408903534822119587389147741629884135357339356892015394157608211624792978515625 : Int) * 2040647867534677840024713027314904244989761305790612931248875790281059423547687833544160998171703538039023901580097644201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P02LogP4 * (q11EdgeS005G005082P02LogY ^ 2)) = q11EdgeS005G005082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P02LogY ^ 2) 4 q11EdgeS005G005082P02LogP4 q11EdgeS005G005082P02LogP5 q11EdgeS005G005082P02LogP4_exact hBridge19
theorem q11EdgeS005G005082P02LogP6_exact : (q11EdgeS005G005082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G005082P02LogP6 := by
  have hBridge1 : q11EdgeS005G005082P02LogP6 = N3.frac (78472719390354803554193892872462983000397990549838686568902746470924331711896253500434881689212692232305481070410976806640625) (2353540540836110692315501525470745863400813713049320596996755286451351116064246782227220817541046475001955786378014393960393648597218805778553841) := by simp only [q11EdgeS005G005082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P02LogP5 = N3.frac (119931220234226014236914221408903534822119587389147741629884135357339356892015394157608211624792978515625) (2040647867534677840024713027314904244989761305790612931248875790281059423547687833544160998171703538039023901580097644201) := by simp only [q11EdgeS005G005082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P02LogY = N3.frac (-25579569155) (1073932058621) := by simp only [q11EdgeS005G005082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1073932058621 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1073932058621 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1153330066533938980421641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-25579569155 : Int) * (-25579569155 : Int) * (1153330066533938980421641 : Int) = (654314358155427414025 : Int) * 1073932058621 * 1073932058621 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogY) = N3.frac (654314358155427414025) (1153330066533938980421641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P02LogY ^ 2) = (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogY) := pow_two q11EdgeS005G005082P02LogY
  have hBridge10 : (q11EdgeS005G005082P02LogY ^ 2) = N3.frac (654314358155427414025) (1153330066533938980421641) := hBridge9.trans hBridge8
  have hInt11 : (2040647867534677840024713027314904244989761305790612931248875790281059423547687833544160998171703538039023901580097644201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1153330066533938980421641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2353540540836110692315501525470745863400813713049320596996755286451351116064246782227220817541046475001955786378014393960393648597218805778553841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (119931220234226014236914221408903534822119587389147741629884135357339356892015394157608211624792978515625 : Int) * (654314358155427414025 : Int) * (2353540540836110692315501525470745863400813713049320596996755286451351116064246782227220817541046475001955786378014393960393648597218805778553841 : Int) = (78472719390354803554193892872462983000397990549838686568902746470924331711896253500434881689212692232305481070410976806640625 : Int) * 2040647867534677840024713027314904244989761305790612931248875790281059423547687833544160998171703538039023901580097644201 * 1153330066533938980421641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P02LogP5 * (q11EdgeS005G005082P02LogY ^ 2)) = N3.frac (78472719390354803554193892872462983000397990549838686568902746470924331711896253500434881689212692232305481070410976806640625) (2353540540836110692315501525470745863400813713049320596996755286451351116064246782227220817541046475001955786378014393960393648597218805778553841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2353540540836110692315501525470745863400813713049320596996755286451351116064246782227220817541046475001955786378014393960393648597218805778553841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2353540540836110692315501525470745863400813713049320596996755286451351116064246782227220817541046475001955786378014393960393648597218805778553841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (78472719390354803554193892872462983000397990549838686568902746470924331711896253500434881689212692232305481070410976806640625 : Int) * 2353540540836110692315501525470745863400813713049320596996755286451351116064246782227220817541046475001955786378014393960393648597218805778553841 = (78472719390354803554193892872462983000397990549838686568902746470924331711896253500434881689212692232305481070410976806640625 : Int) * 2353540540836110692315501525470745863400813713049320596996755286451351116064246782227220817541046475001955786378014393960393648597218805778553841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P02LogP5 * (q11EdgeS005G005082P02LogY ^ 2)) = q11EdgeS005G005082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P02LogY ^ 2) 5 q11EdgeS005G005082P02LogP5 q11EdgeS005G005082P02LogP6 q11EdgeS005G005082P02LogP5_exact hBridge19
def q11EdgeS005G005082P02LogPositive : QI := ⟨((709735798449 : Rat) / 1099511627776), ((709735798451 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G005082P02LogPositive_exact : logPos q11EdgeS005G005082P02LogArgument q11EdgeS005G005082P02LogK = q11EdgeS005G005082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G005082P02LogArgument q11EdgeS005G005082P02LogK q11EdgeS005G005082P02LogDown q11EdgeS005G005082P02LogUp q11EdgeS005G005082P02LogY q11EdgeS005G005082P02LogH0 q11EdgeS005G005082P02LogP6 q11EdgeS005G005082P02LogPositive
    q11EdgeS005G005082P02LogDown_exact q11EdgeS005G005082P02LogUp_exact q11EdgeS005G005082P02LogY_exact q11EdgeS005G005082P02LogH0_exact q11EdgeS005G005082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P02LogDown = N3.frac (524176244733) (549755813888) := by simp only [q11EdgeS005G005082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082P02LogUp = N3.frac (1048352489467) (1099511627776) := by simp only [q11EdgeS005G005082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G005082P02LogY = N3.frac (-25579569155) (1073932058621) := by simp only [q11EdgeS005G005082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G005082P02LogH0 = N3.frac (202062356424529936417652074018629886205413085256195661723922475952314358838487386619147256637413004997852373691727128038724) (202024138885933106162446589704175520253986369273270680193638703237824882931221095520871938818998650265863366256429666775899) := by simp only [q11EdgeS005G005082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G005082P02LogP6 = N3.frac (78472719390354803554193892872462983000397990549838686568902746470924331711896253500434881689212692232305481070410976806640625) (2353540540836110692315501525470745863400813713049320596996755286451351116064246782227220817541046475001955786378014393960393648597218805778553841) := by simp only [q11EdgeS005G005082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (524176244733 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G005082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1073932058621 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-25579569155 : Int) * 1 < (0 : Int) * 1073932058621 := by decide +kernel
  have hBridge16 : q11EdgeS005G005082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G005082P02LogY) = N3.frac (25579569155) (1073932058621) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-25579569155) (1073932058621))
  have hInt18 : (1073932058621 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (202024138885933106162446589704175520253986369273270680193638703237824882931221095520871938818998650265863366256429666775899 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (216960199364904958199533207322966159865877262335317081290115343476898174680624595866032883528798783985839053885676418218138260937975279 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-25579569155 : Int) * (202062356424529936417652074018629886205413085256195661723922475952314358838487386619147256637413004997852373691727128038724 : Int) * (216960199364904958199533207322966159865877262335317081290115343476898174680624595866032883528798783985839053885676418218138260937975279 : Int) = (-5168668019783522046963084190088721932541144549652767821278061491481049624208573581619698898285238721638925419328436723056080075958220 : Int) * 1073932058621 * 202024138885933106162446589704175520253986369273270680193638703237824882931221095520871938818998650265863366256429666775899 := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogH0) = N3.frac (-5168668019783522046963084190088721932541144549652767821278061491481049624208573581619698898285238721638925419328436723056080075958220) (216960199364904958199533207322966159865877262335317081290115343476898174680624595866032883528798783985839053885676418218138260937975279) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (216960199364904958199533207322966159865877262335317081290115343476898174680624595866032883528798783985839053885676418218138260937975279 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (216960199364904958199533207322966159865877262335317081290115343476898174680624595866032883528798783985839053885676418218138260937975279 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-5168668019783522046963084190088721932541144549652767821278061491481049624208573581619698898285238721638925419328436723056080075958220 : Int) * (216960199364904958199533207322966159865877262335317081290115343476898174680624595866032883528798783985839053885676418218138260937975279 : Int) = (-10337336039567044093926168380177443865082289099305535642556122982962099248417147163239397796570477443277850838656873446112160151916440 : Int) * 1 * 216960199364904958199533207322966159865877262335317081290115343476898174680624595866032883528798783985839053885676418218138260937975279 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogH0)) = N3.frac (-10337336039567044093926168380177443865082289099305535642556122982962099248417147163239397796570477443277850838656873446112160151916440) (216960199364904958199533207322966159865877262335317081290115343476898174680624595866032883528798783985839053885676418218138260937975279) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1073932058621 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2353540540836110692315501525470745863400813713049320596996755286451351116064246782227220817541046475001955786378014393960393648597218805778553841 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2527542638068106072373416078478863971194355930901583640038142114836064053841762450133054327965402668065485792666163907400255260177544460944937497117416713261 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (25579569155 : Int) * (78472719390354803554193892872462983000397990549838686568902746470924331711896253500434881689212692232305481070410976806640625 : Int) * (2527542638068106072373416078478863971194355930901583640038142114836064053841762450133054327965402668065485792666163907400255260177544460944937497117416713261 : Int) = (2007298352426490137500942473009828468836269791792635157183617475822441139796609752599784878743459278459989378126121005496564930419921875 : Int) * 1073932058621 * 2353540540836110692315501525470745863400813713049320596996755286451351116064246782227220817541046475001955786378014393960393648597218805778553841 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G005082P02LogY) * q11EdgeS005G005082P02LogP6) = N3.frac (2007298352426490137500942473009828468836269791792635157183617475822441139796609752599784878743459278459989378126121005496564930419921875) (2527542638068106072373416078478863971194355930901583640038142114836064053841762450133054327965402668065485792666163907400255260177544460944937497117416713261) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1073932058621 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1073932058621 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1153330066533938980421641 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-25579569155 : Int) * (-25579569155 : Int) * (1153330066533938980421641 : Int) = (654314358155427414025 : Int) * 1073932058621 * 1073932058621 := by decide +kernel
  have hBridge37 : (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogY) = N3.frac (654314358155427414025) (1153330066533938980421641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G005082P02LogY ^ 2) = (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogY) := pow_two q11EdgeS005G005082P02LogY
  have hBridge39 : (q11EdgeS005G005082P02LogY ^ 2) = N3.frac (654314358155427414025) (1153330066533938980421641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1153330066533938980421641 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1153330066533938980421641 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1153330066533938980421641 - (654314358155427414025 : Int) * 1) * (1153330066533938980421641 : Int) = (1152675752175783553007616 : Int) * 1 * 1153330066533938980421641 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G005082P02LogY ^ 2)) = N3.frac (1152675752175783553007616) (1153330066533938980421641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2527542638068106072373416078478863971194355930901583640038142114836064053841762450133054327965402668065485792666163907400255260177544460944937497117416713261 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1153330066533938980421641 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (2526108696920704846533123350888540115962793408980045573164469382522060321966730998889600338355298597890966902027335449649270977815600648816187436000908148736 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1152675752175783553007616 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2007298352426490137500942473009828468836269791792635157183617475822441139796609752599784878743459278459989378126121005496564930419921875 : Int) * 1153330066533938980421641 * (2526108696920704846533123350888540115962793408980045573164469382522060321966730998889600338355298597890966902027335449649270977815600648816187436000908148736 : Int) = (2007298352426490137500942473009828468836269791792635157183617475822441139796609752599784878743459278459989378126121005496564930419921875 : Int) * 2527542638068106072373416078478863971194355930901583640038142114836064053841762450133054327965402668065485792666163907400255260177544460944937497117416713261 * (1152675752175783553007616 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G005082P02LogY) * q11EdgeS005G005082P02LogP6) / ((1 : Rat) - (q11EdgeS005G005082P02LogY ^ 2))) = N3.frac (2007298352426490137500942473009828468836269791792635157183617475822441139796609752599784878743459278459989378126121005496564930419921875) (2526108696920704846533123350888540115962793408980045573164469382522060321966730998889600338355298597890966902027335449649270977815600648816187436000908148736) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2526108696920704846533123350888540115962793408980045573164469382522060321966730998889600338355298597890966902027335449649270977815600648816187436000908148736 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1263054348460352423266561675444270057981396704490022786582234691261030160983365499444800169177649298945483451013667724824635488907800324408093718000454074368 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (2007298352426490137500942473009828468836269791792635157183617475822441139796609752599784878743459278459989378126121005496564930419921875 : Int) * (1263054348460352423266561675444270057981396704490022786582234691261030160983365499444800169177649298945483451013667724824635488907800324408093718000454074368 : Int) = (2007298352426490137500942473009828468836269791792635157183617475822441139796609752599784878743459278459989378126121005496564930419921875 : Int) * 1 * 2526108696920704846533123350888540115962793408980045573164469382522060321966730998889600338355298597890966902027335449649270977815600648816187436000908148736 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G005082P02LogY) * q11EdgeS005G005082P02LogP6) / ((1 : Rat) - (q11EdgeS005G005082P02LogY ^ 2)))) = N3.frac (2007298352426490137500942473009828468836269791792635157183617475822441139796609752599784878743459278459989378126121005496564930419921875) (1263054348460352423266561675444270057981396704490022786582234691261030160983365499444800169177649298945483451013667724824635488907800324408093718000454074368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G005082P02LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G005082P02LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G005082P02LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G005082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((1048352489467 : Int) * 549755813888 - (524176244733 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G005082P02LogUp - q11EdgeS005G005082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1048352489466 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (524176244733 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (1048352489466 : Int) = (1 : Int) * 1099511627776 * (524176244733 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G005082P02LogUp - q11EdgeS005G005082P02LogDown) / q11EdgeS005G005082P02LogDown) = N3.frac (1) (1048352489466) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (216960199364904958199533207322966159865877262335317081290115343476898174680624595866032883528798783985839053885676418218138260937975279 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1263054348460352423266561675444270057981396704490022786582234691261030160983365499444800169177649298945483451013667724824635488907800324408093718000454074368 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (41680793499191629967796535289660911913386091248170751957213744811613995312451061481678405582862426865200953883451034919212971133957410705467092694014984454144 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-10337336039567044093926168380177443865082289099305535642556122982962099248417147163239397796570477443277850838656873446112160151916440 : Int) * 1263054348460352423266561675444270057981396704490022786582234691261030160983365499444800169177649298945483451013667724824635488907800324408093718000454074368 - (2007298352426490137500942473009828468836269791792635157183617475822441139796609752599784878743459278459989378126121005496564930419921875 : Int) * 216960199364904958199533207322966159865877262335317081290115343476898174680624595866032883528798783985839053885676418218138260937975279) * (41680793499191629967796535289660911913386091248170751957213744811613995312451061481678405582862426865200953883451034919212971133957410705467092694014984454144 : Int) = (-1985932765816962993908287097949242042201648048420834306516887880327037826515661646526353009870464027666808743314710758238730441756641495570946941708576689715 : Int) * 216960199364904958199533207322966159865877262335317081290115343476898174680624595866032883528798783985839053885676418218138260937975279 * 1263054348460352423266561675444270057981396704490022786582234691261030160983365499444800169177649298945483451013667724824635488907800324408093718000454074368 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082P02LogY) * q11EdgeS005G005082P02LogP6) / ((1 : Rat) - (q11EdgeS005G005082P02LogY ^ 2))))) = N3.frac (-1985932765816962993908287097949242042201648048420834306516887880327037826515661646526353009870464027666808743314710758238730441756641495570946941708576689715) (41680793499191629967796535289660911913386091248170751957213744811613995312451061481678405582862426865200953883451034919212971133957410705467092694014984454144) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G005082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (41680793499191629967796535289660911913386091248170751957213744811613995312451061481678405582862426865200953883451034919212971133957410705467092694014984454144 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (19874951123805823310755031246977287251179738639912963846785423665816304832673578968848421851569379265404202405667798480612264220217423775418802592284672000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1985932765816962993908287097949242042201648048420834306516887880327037826515661646526353009870464027666808743314710758238730441756641495570946941708576689715 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 41680793499191629967796535289660911913386091248170751957213744811613995312451061481678405582862426865200953883451034919212971133957410705467092694014984454144) * (19874951123805823310755031246977287251179738639912963846785423665816304832673578968848421851569379265404202405667798480612264220217423775418802592284672000000000000000000000 : Int) = (12829299798798090176832347647449542477254898259078387708304628101832601049703353637649370527656263719790742119735672109722044860255679461836362187919345919838139289917996849 : Int) * 41680793499191629967796535289660911913386091248170751957213744811613995312451061481678405582862426865200953883451034919212971133957410705467092694014984454144 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082P02LogY) * q11EdgeS005G005082P02LogP6) / ((1 : Rat) - (q11EdgeS005G005082P02LogY ^ 2))))) + ((q11EdgeS005G005082P02LogK : Rat) * L2.lo)) = N3.frac (12829299798798090176832347647449542477254898259078387708304628101832601049703353637649370527656263719790742119735672109722044860255679461836362187919345919838139289917996849) (19874951123805823310755031246977287251179738639912963846785423665816304832673578968848421851569379265404202405667798480612264220217423775418802592284672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (216960199364904958199533207322966159865877262335317081290115343476898174680624595866032883528798783985839053885676418218138260937975279 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1263054348460352423266561675444270057981396704490022786582234691261030160983365499444800169177649298945483451013667724824635488907800324408093718000454074368 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (41680793499191629967796535289660911913386091248170751957213744811613995312451061481678405582862426865200953883451034919212971133957410705467092694014984454144 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-10337336039567044093926168380177443865082289099305535642556122982962099248417147163239397796570477443277850838656873446112160151916440 : Int) * 1263054348460352423266561675444270057981396704490022786582234691261030160983365499444800169177649298945483451013667724824635488907800324408093718000454074368 + (2007298352426490137500942473009828468836269791792635157183617475822441139796609752599784878743459278459989378126121005496564930419921875 : Int) * 216960199364904958199533207322966159865877262335317081290115343476898174680624595866032883528798783985839053885676418218138260937975279) * (41680793499191629967796535289660911913386091248170751957213744811613995312451061481678405582862426865200953883451034919212971133957410705467092694014984454144 : Int) = (-1985932765816962993775805406689093693126585845202185627573694074068723906141542893122071894643887783995222941317642445860371142800317509208173656300861845965 : Int) * 216960199364904958199533207322966159865877262335317081290115343476898174680624595866032883528798783985839053885676418218138260937975279 * 1263054348460352423266561675444270057981396704490022786582234691261030160983365499444800169177649298945483451013667724824635488907800324408093718000454074368 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082P02LogY) * q11EdgeS005G005082P02LogP6) / ((1 : Rat) - (q11EdgeS005G005082P02LogY ^ 2))))) = N3.frac (-1985932765816962993775805406689093693126585845202185627573694074068723906141542893122071894643887783995222941317642445860371142800317509208173656300861845965) (41680793499191629967796535289660911913386091248170751957213744811613995312451061481678405582862426865200953883451034919212971133957410705467092694014984454144) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (41680793499191629967796535289660911913386091248170751957213744811613995312451061481678405582862426865200953883451034919212971133957410705467092694014984454144 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1048352489466 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (41680793499191629967796535289660911913386091248170751957213744811613995312451061481678405582862426865200953883451034919212971133957410705467092694014984454144 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-1985932765816962993775805406689093693126585845202185627573694074068723906141542893122071894643887783995222941317642445860371142800317509208173656300861845965 : Int) * 1048352489466 + (1 : Int) * 41680793499191629967796535289660911913386091248170751957213744811613995312451061481678405582862426865200953883451034919212971133957410705467092694014984454144) * (41680793499191629967796535289660911913386091248170751957213744811613995312451061481678405582862426865200953883451034919212971133957410705467092694014984454144 : Int) = (-1985932765777204616781420051356176693962079077571736535815605564204991900240696617206322438255713787962507512991935895948539166732677085752817150369705554381 : Int) * 41680793499191629967796535289660911913386091248170751957213744811613995312451061481678405582862426865200953883451034919212971133957410705467092694014984454144 * 1048352489466 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082P02LogY) * q11EdgeS005G005082P02LogP6) / ((1 : Rat) - (q11EdgeS005G005082P02LogY ^ 2))))) + ((q11EdgeS005G005082P02LogUp - q11EdgeS005G005082P02LogDown) / q11EdgeS005G005082P02LogDown)) = N3.frac (-1985932765777204616781420051356176693962079077571736535815605564204991900240696617206322438255713787962507512991935895948539166732677085752817150369705554381) (41680793499191629967796535289660911913386091248170751957213744811613995312451061481678405582862426865200953883451034919212971133957410705467092694014984454144) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G005082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (41680793499191629967796535289660911913386091248170751957213744811613995312451061481678405582862426865200953883451034919212971133957410705467092694014984454144 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (19874951123805823310755031246977287251179738639912963846785423665816304832673578968848421851569379265404202405667798480612264220217423775418802592284672000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-1985932765777204616781420051356176693962079077571736535815605564204991900240696617206322438255713787962507512991935895948539166732677085752817150369705554381 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 41680793499191629967796535289660911913386091248170751957213744811613995312451061481678405582862426865200953883451034919212971133957410705467092694014984454144) * (19874951123805823310755031246977287251179738639912963846785423665816304832673578968848421851569379265404202405667798480612264220217423775418802592284672000000000000000000000 : Int) = (12829299798817048448416166006868534032567706060391196070604865951721505944642861491220139154311461483799254443070193064405058885422865934127041529461031284580164232647000271 : Int) * 41680793499191629967796535289660911913386091248170751957213744811613995312451061481678405582862426865200953883451034919212971133957410705467092694014984454144 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082P02LogY) * q11EdgeS005G005082P02LogP6) / ((1 : Rat) - (q11EdgeS005G005082P02LogY ^ 2))))) + ((q11EdgeS005G005082P02LogUp - q11EdgeS005G005082P02LogDown) / q11EdgeS005G005082P02LogDown)) + ((q11EdgeS005G005082P02LogK : Rat) * L2.hi)) = N3.frac (12829299798817048448416166006868534032567706060391196070604865951721505944642861491220139154311461483799254443070193064405058885422865934127041529461031284580164232647000271) (19874951123805823310755031246977287251179738639912963846785423665816304832673578968848421851569379265404202405667798480612264220217423775418802592284672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (19874951123805823310755031246977287251179738639912963846785423665816304832673578968848421851569379265404202405667798480612264220217423775418802592284672000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (709735798449 : Int) * 19874951123805823310755031246977287251179738639912963846785423665816304832673578968848421851569379265404202405667798480612264220217423775418802592284672000000000000000000000 ≤ (12829299798798090176832347647449542477254898259078387708304628101832601049703353637649370527656263719790742119735672109722044860255679461836362187919345919838139289917996849 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (12829299798798090176832347647449542477254898259078387708304628101832601049703353637649370527656263719790742119735672109722044860255679461836362187919345919838139289917996849 : Int) * 1099511627776 < ((709735798449 : Int)+1) * 19874951123805823310755031246977287251179738639912963846785423665816304832673578968848421851569379265404202405667798480612264220217423775418802592284672000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082P02LogY) * q11EdgeS005G005082P02LogP6) / ((1 : Rat) - (q11EdgeS005G005082P02LogY ^ 2))))) + ((q11EdgeS005G005082P02LogK : Rat) * L2.lo))) = N3.frac (709735798449) 1099511627776 := root129_rdn_cert (709735798449 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (19874951123805823310755031246977287251179738639912963846785423665816304832673578968848421851569379265404202405667798480612264220217423775418802592284672000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((709735798451 : Int)-1) * 19874951123805823310755031246977287251179738639912963846785423665816304832673578968848421851569379265404202405667798480612264220217423775418802592284672000000000000000000000 < (12829299798817048448416166006868534032567706060391196070604865951721505944642861491220139154311461483799254443070193064405058885422865934127041529461031284580164232647000271 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (12829299798817048448416166006868534032567706060391196070604865951721505944642861491220139154311461483799254443070193064405058885422865934127041529461031284580164232647000271 : Int) * 1099511627776 ≤ (709735798451 : Int) * 19874951123805823310755031246977287251179738639912963846785423665816304832673578968848421851569379265404202405667798480612264220217423775418802592284672000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082P02LogY) * q11EdgeS005G005082P02LogP6) / ((1 : Rat) - (q11EdgeS005G005082P02LogY ^ 2))))) + ((q11EdgeS005G005082P02LogUp - q11EdgeS005G005082P02LogDown) / q11EdgeS005G005082P02LogDown)) + ((q11EdgeS005G005082P02LogK : Rat) * L2.hi))) = N3.frac (709735798451) 1099511627776 := root129_rup_cert (709735798451 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G005082P02LogPositive.lo = N3.frac (709735798449) (1099511627776) := by simp only [q11EdgeS005G005082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G005082P02LogPositive.hi = N3.frac (709735798451) (1099511627776) := by simp only [q11EdgeS005G005082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (709735798449 : Int) * 1099511627776 = (709735798449 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082P02LogY) * q11EdgeS005G005082P02LogP6) / ((1 : Rat) - (q11EdgeS005G005082P02LogY ^ 2))))) + ((q11EdgeS005G005082P02LogK : Rat) * L2.lo))) = q11EdgeS005G005082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (709735798451 : Int) * 1099511627776 = (709735798451 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G005082P02LogY * q11EdgeS005G005082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082P02LogY) * q11EdgeS005G005082P02LogP6) / ((1 : Rat) - (q11EdgeS005G005082P02LogY ^ 2))))) + ((q11EdgeS005G005082P02LogUp - q11EdgeS005G005082P02LogDown) / q11EdgeS005G005082P02LogDown)) + ((q11EdgeS005G005082P02LogK : Rat) * L2.hi))) = q11EdgeS005G005082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G005082P02LogValue : QI := ⟨((709735798449 : Rat) / 1099511627776), ((709735798451 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G005082P02LogValue_exact : logI q11EdgeS005G005082P02LogArgument = q11EdgeS005G005082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G005082P02LogArgument q11EdgeS005G005082P02LogK q11EdgeS005G005082P02LogPositive q11EdgeS005G005082P02LogValue q11EdgeS005G005082P02LogK_exact q11EdgeS005G005082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P02LogArgument = N3.frac (242188716262002507604924051359096531886201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (127003709306597597437112105862930025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 127003709306597597437112105862930025000000 < (242188716262002507604924051359096531886201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G005082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082P02LogPositive.lo = N3.frac (709735798449) (1099511627776) := by simp only [q11EdgeS005G005082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G005082P02LogPositive.hi = N3.frac (709735798451) (1099511627776) := by simp only [q11EdgeS005G005082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G005082P02LogValue.lo = N3.frac (709735798449) (1099511627776) := by simp only [q11EdgeS005G005082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G005082P02LogValue.hi = N3.frac (709735798451) (1099511627776) := by simp only [q11EdgeS005G005082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (709735798449 : Int) * 1099511627776 = (709735798449 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G005082P02LogPositive.lo = q11EdgeS005G005082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (709735798451 : Int) * 1099511627776 = (709735798451 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G005082P02LogPositive.hi = q11EdgeS005G005082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G005082P02AtanMagnitude : Rat := ((279604456225730138101 : Rat) / 404981560470000000000)
def q11EdgeS005G005082P02AtanReduced : Rat := ((279604456225730138101 : Rat) / 404981560470000000000)
def q11EdgeS005G005082P02AtanRatio : Rat := ((-96526856507079447596 : Rat) / 2458739610557190414303)
def q11EdgeS005G005082P02AtanDown : Rat := ((-21582684207 : Rat) / 549755813888)
def q11EdgeS005G005082P02AtanUp : Rat := ((-43165368413 : Rat) / 1099511627776)
def q11EdgeS005G005082P02AtanIndex : Nat := 3
theorem q11EdgeS005G005082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G005082P02AtanArgument = q11EdgeS005G005082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G005082P02AtanArgument = N3.frac (279604456225730138101) (404981560470000000000) := by simp only [q11EdgeS005G005082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 404981560470000000000 ≤ (279604456225730138101 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G005082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G005082P02AtanMagnitude = N3.frac (279604456225730138101) (404981560470000000000) := by simp only [q11EdgeS005G005082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (279604456225730138101 : Int) * 404981560470000000000 = (279604456225730138101 : Int) * 404981560470000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G005082P02AtanArgument = q11EdgeS005G005082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G005082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G005082P02AtanMagnitude = q11EdgeS005G005082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G005082P02AtanMagnitude = N3.frac (279604456225730138101) (404981560470000000000) := by simp only [q11EdgeS005G005082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (279604456225730138101 : Int) * 1 ≤ (1 : Int) * 404981560470000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G005082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G005082P02AtanReduced = N3.frac (279604456225730138101) (404981560470000000000) := by simp only [q11EdgeS005G005082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (279604456225730138101 : Int) * 404981560470000000000 = (279604456225730138101 : Int) * 404981560470000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G005082P02AtanMagnitude = q11EdgeS005G005082P02AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G005082P02AtanIndex_exact : atIdx q11EdgeS005G005082P02AtanReduced = q11EdgeS005G005082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G005082P02AtanReduced = N3.frac (279604456225730138101) (404981560470000000000) := by simp only [q11EdgeS005G005082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 404981560470000000000 ≤ (279604456225730138101 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G005082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 404981560470000000000 ≤ (279604456225730138101 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G005082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 404981560470000000000 ≤ (279604456225730138101 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G005082P02AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G005082P02AtanIndex]
theorem q11EdgeS005G005082P02AtanRatio_exact : (q11EdgeS005G005082P02AtanReduced - (q11EdgeS005G005082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G005082P02AtanReduced * ((q11EdgeS005G005082P02AtanIndex : Rat) / 4)) = q11EdgeS005G005082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G005082P02AtanReduced = N3.frac (279604456225730138101) (404981560470000000000) := by simp only [q11EdgeS005G005082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G005082P02AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G005082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G005082P02AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G005082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((279604456225730138101 : Int) * 4 - (3 : Int) * 404981560470000000000) * (404981560470000000000 : Int) = (-24131714126769861899 : Int) * 404981560470000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G005082P02AtanReduced - ((q11EdgeS005G005082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-24131714126769861899) (404981560470000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (539975413960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (279604456225730138101 : Int) * (3 : Int) * (539975413960000000000 : Int) = (279604456225730138101 : Int) * 404981560470000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082P02AtanReduced * ((q11EdgeS005G005082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (279604456225730138101) (539975413960000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (539975413960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (539975413960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 539975413960000000000 + (279604456225730138101 : Int) * 1) * (539975413960000000000 : Int) = (819579870185730138101 : Int) * 1 * 539975413960000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G005082P02AtanReduced * ((q11EdgeS005G005082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (819579870185730138101) (539975413960000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (539975413960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2458739610557190414303 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (819579870185730138101 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-24131714126769861899 : Int) * 539975413960000000000 * (2458739610557190414303 : Int) = (-96526856507079447596 : Int) * 404981560470000000000 * (819579870185730138101 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G005082P02AtanReduced - ((q11EdgeS005G005082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G005082P02AtanReduced * ((q11EdgeS005G005082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-96526856507079447596) (2458739610557190414303) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G005082P02AtanRatio = N3.frac (-96526856507079447596) (2458739610557190414303) := by simp only [q11EdgeS005G005082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (2458739610557190414303 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (2458739610557190414303 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-96526856507079447596 : Int) * 2458739610557190414303 = (-96526856507079447596 : Int) * 2458739610557190414303 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G005082P02AtanReduced - ((q11EdgeS005G005082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G005082P02AtanReduced * ((q11EdgeS005G005082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G005082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G005082P02AtanDown_exact : rdn q11EdgeS005G005082P02AtanRatio = q11EdgeS005G005082P02AtanDown := by
  have hBridge1 : q11EdgeS005G005082P02AtanRatio = N3.frac (-96526856507079447596) (2458739610557190414303) := by simp only [q11EdgeS005G005082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2458739610557190414303 : Nat) := by decide +kernel
  have hInt3 : (-43165368414 : Int) * 2458739610557190414303 ≤ (-96526856507079447596 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-96526856507079447596 : Int) * 1099511627776 < ((-43165368414 : Int)+1) * 2458739610557190414303 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G005082P02AtanRatio) = N3.frac (-43165368414) 1099511627776 := root129_rdn_cert (-43165368414 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G005082P02AtanDown = N3.frac (-21582684207) (549755813888) := by simp only [q11EdgeS005G005082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-43165368414 : Int) * 549755813888 = (-21582684207 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G005082P02AtanRatio) = q11EdgeS005G005082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G005082P02AtanUp_exact : rup q11EdgeS005G005082P02AtanRatio = q11EdgeS005G005082P02AtanUp := by
  have hBridge1 : q11EdgeS005G005082P02AtanRatio = N3.frac (-96526856507079447596) (2458739610557190414303) := by simp only [q11EdgeS005G005082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2458739610557190414303 : Nat) := by decide +kernel
  have hInt3 : ((-43165368413 : Int)-1) * 2458739610557190414303 < (-96526856507079447596 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-96526856507079447596 : Int) * 1099511627776 ≤ (-43165368413 : Int) * 2458739610557190414303 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G005082P02AtanRatio) = N3.frac (-43165368413) 1099511627776 := root129_rup_cert (-43165368413 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G005082P02AtanUp = N3.frac (-43165368413) (1099511627776) := by simp only [q11EdgeS005G005082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-43165368413 : Int) * 1099511627776 = (-43165368413 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G005082P02AtanRatio) = q11EdgeS005G005082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G005082P02AtanH0 : Rat := ((138623873344669349644489001132154892447855257287005972569422678336784651659687995226880032205056512604007731022717247579 : Rat) / (55 * 2 ^ 390))
def q11EdgeS005G005082P02AtanH1 : Rat := ((458479562190120500912186269058325195498330726549015111482291137076097307294855825441019378019727 : Rat) / (165 * 2 ^ 312))
def q11EdgeS005G005082P02AtanH2 : Rat := ((303342925263227218689358999682413086691434549462770617321233965802054299 : Rat) / (55 * 2 ^ 234))
def q11EdgeS005G005082P02AtanH3 : Rat := ((1003579416759450208140465569191946180541439784135 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G005082P02AtanH4 : Rat := ((3320353693622018445472343 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G005082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G005082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G005082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G005082P02AtanP1 : Rat := ((465812257579087218849 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G005082P02AtanP2 : Rat := ((216981059310925898159153271420269620884801 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G005082P02AtanP3 : Rat := ((101072437089524215560541325293320864372367461809760017704814049 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G005082P02AtanP4 : Rat := ((47080780099691542402873368898245224507525174323744621860714540906796360874112809601 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G005082P02AtanP5 : Rat := ((21930804466821880379665367504532305268934057272520299871542157349155990443767527853837224969128555369249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G005082P02AtanP6 : Rat := ((10215637539215830282449050744941628728218277262941637186201325310966328813662072476455642903861268079819940096920509667774401 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G005082P02AtanH6_exact : hsum (-q11EdgeS005G005082P02AtanDown ^ 2) 6 0 = q11EdgeS005G005082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G005082P02AtanDown = N3.frac (-21582684207) (549755813888) := by simp only [q11EdgeS005G005082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21582684207 : Int) * (-21582684207 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (465812257579087218849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G005082P02AtanDown * q11EdgeS005G005082P02AtanDown) = N3.frac (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P02AtanDown ^ 2) = (q11EdgeS005G005082P02AtanDown * q11EdgeS005G005082P02AtanDown) := pow_two q11EdgeS005G005082P02AtanDown
  have hBridge8 : (q11EdgeS005G005082P02AtanDown ^ 2) = N3.frac (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P02AtanDown ^ 2)) = N3.frac (-465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G005082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G005082P02AtanH5_exact : hsum (-q11EdgeS005G005082P02AtanDown ^ 2) 5 1 = q11EdgeS005G005082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G005082P02AtanDown = N3.frac (-21582684207) (549755813888) := by simp only [q11EdgeS005G005082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21582684207 : Int) * (-21582684207 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (465812257579087218849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G005082P02AtanDown * q11EdgeS005G005082P02AtanDown) = N3.frac (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P02AtanDown ^ 2) = (q11EdgeS005G005082P02AtanDown * q11EdgeS005G005082P02AtanDown) := pow_two q11EdgeS005G005082P02AtanDown
  have hBridge8 : (q11EdgeS005G005082P02AtanDown ^ 2) = N3.frac (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P02AtanDown ^ 2)) = N3.frac (-465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-465812257579087218849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P02AtanDown ^ 2)) * q11EdgeS005G005082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G005082P02AtanDown ^ 2)) * q11EdgeS005G005082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G005082P02AtanDown ^ 2)) * q11EdgeS005G005082P02AtanH6)) = q11EdgeS005G005082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P02AtanDown ^ 2) 5 0 q11EdgeS005G005082P02AtanH6 q11EdgeS005G005082P02AtanH5 q11EdgeS005G005082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b2e1fd02e2bb8f01 : q11EdgeS005G005082P02AtanH4 = N3.frac (3320353693622018445472343) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G005082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P02AtanH4_exact : hsum (-q11EdgeS005G005082P02AtanDown ^ 2) 4 2 = q11EdgeS005G005082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G005082P02AtanDown = N3.frac (-21582684207) (549755813888) := by simp only [q11EdgeS005G005082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21582684207 : Int) * (-21582684207 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (465812257579087218849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G005082P02AtanDown * q11EdgeS005G005082P02AtanDown) = N3.frac (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P02AtanDown ^ 2) = (q11EdgeS005G005082P02AtanDown * q11EdgeS005G005082P02AtanDown) := pow_two q11EdgeS005G005082P02AtanDown
  have hBridge8 : (q11EdgeS005G005082P02AtanDown ^ 2) = N3.frac (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P02AtanDown ^ 2)) = N3.frac (-465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P02AtanH4 = N3.frac (3320353693622018445472343) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b2e1fd02e2bb8f01
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-465812257579087218849 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-465812257579087218849 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P02AtanDown ^ 2)) * q11EdgeS005G005082P02AtanH5) = N3.frac (-465812257579087218849) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-465812257579087218849 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320353693622018445472343 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G005082P02AtanDown ^ 2)) * q11EdgeS005G005082P02AtanH5)) = N3.frac (3320353693622018445472343) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320353693622018445472343 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320353693622018445472343 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G005082P02AtanDown ^ 2)) * q11EdgeS005G005082P02AtanH5)) = q11EdgeS005G005082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P02AtanDown ^ 2) 4 1 q11EdgeS005G005082P02AtanH5 q11EdgeS005G005082P02AtanH4 q11EdgeS005G005082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7133b5d2720a9799 : q11EdgeS005G005082P02AtanH3 = N3.frac (1003579416759450208140465569191946180541439784135) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G005082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P02AtanH3_exact : hsum (-q11EdgeS005G005082P02AtanDown ^ 2) 3 3 = q11EdgeS005G005082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G005082P02AtanDown = N3.frac (-21582684207) (549755813888) := by simp only [q11EdgeS005G005082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21582684207 : Int) * (-21582684207 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (465812257579087218849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G005082P02AtanDown * q11EdgeS005G005082P02AtanDown) = N3.frac (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P02AtanDown ^ 2) = (q11EdgeS005G005082P02AtanDown * q11EdgeS005G005082P02AtanDown) := pow_two q11EdgeS005G005082P02AtanDown
  have hBridge8 : (q11EdgeS005G005082P02AtanDown ^ 2) = N3.frac (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P02AtanDown ^ 2)) = N3.frac (-465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P02AtanH3 = N3.frac (1003579416759450208140465569191946180541439784135) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7133b5d2720a9799
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P02AtanH4 = N3.frac (3320353693622018445472343) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b2e1fd02e2bb8f01
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-465812257579087218849 : Int) * (3320353693622018445472343 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-171851272220792589223964757214056496001977023 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P02AtanDown ^ 2)) * q11EdgeS005G005082P02AtanH4) = N3.frac (-171851272220792589223964757214056496001977023) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-171851272220792589223964757214056496001977023 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003579416759450208140465569191946180541439784135 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G005082P02AtanDown ^ 2)) * q11EdgeS005G005082P02AtanH4)) = N3.frac (1003579416759450208140465569191946180541439784135) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003579416759450208140465569191946180541439784135 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003579416759450208140465569191946180541439784135 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G005082P02AtanDown ^ 2)) * q11EdgeS005G005082P02AtanH4)) = q11EdgeS005G005082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P02AtanDown ^ 2) 3 2 q11EdgeS005G005082P02AtanH4 q11EdgeS005G005082P02AtanH3 q11EdgeS005G005082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b1c672243e57d5b3 : q11EdgeS005G005082P02AtanH2 = N3.frac (303342925263227218689358999682413086691434549462770617321233965802054299) (((55 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G005082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P02AtanH2_exact : hsum (-q11EdgeS005G005082P02AtanDown ^ 2) 2 4 = q11EdgeS005G005082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G005082P02AtanDown = N3.frac (-21582684207) (549755813888) := by simp only [q11EdgeS005G005082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21582684207 : Int) * (-21582684207 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (465812257579087218849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G005082P02AtanDown * q11EdgeS005G005082P02AtanDown) = N3.frac (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P02AtanDown ^ 2) = (q11EdgeS005G005082P02AtanDown * q11EdgeS005G005082P02AtanDown) := pow_two q11EdgeS005G005082P02AtanDown
  have hBridge8 : (q11EdgeS005G005082P02AtanDown ^ 2) = N3.frac (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P02AtanDown ^ 2)) = N3.frac (-465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P02AtanH2 = N3.frac (303342925263227218689358999682413086691434549462770617321233965802054299) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b1c672243e57d5b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P02AtanH3 = N3.frac (1003579416759450208140465569191946180541439784135) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7133b5d2720a9799
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-465812257579087218849 : Int) * (1003579416759450208140465569191946180541439784135 : Int) * (((11 * 2 ^ 234 : Nat) : Int) : Int) = (-66782799111517591554051651555206643282849062545278221183420009022945 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P02AtanDown ^ 2)) * q11EdgeS005G005082P02AtanH3) = N3.frac (-66782799111517591554051651555206643282849062545278221183420009022945) (((11 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 234 : Nat) : Int) + (-66782799111517591554051651555206643282849062545278221183420009022945 : Int) * 5) * (((55 * 2 ^ 234 : Nat) : Int) : Int) = (303342925263227218689358999682413086691434549462770617321233965802054299 : Int) * 5 * ((11 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G005082P02AtanDown ^ 2)) * q11EdgeS005G005082P02AtanH3)) = N3.frac (303342925263227218689358999682413086691434549462770617321233965802054299) (((55 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (303342925263227218689358999682413086691434549462770617321233965802054299 : Int) * ((55 * 2 ^ 234 : Nat) : Int) = (303342925263227218689358999682413086691434549462770617321233965802054299 : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G005082P02AtanDown ^ 2)) * q11EdgeS005G005082P02AtanH3)) = q11EdgeS005G005082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P02AtanDown ^ 2) 2 3 q11EdgeS005G005082P02AtanH3 q11EdgeS005G005082P02AtanH2 q11EdgeS005G005082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_da1639b059972fd3 : q11EdgeS005G005082P02AtanH1 = N3.frac (458479562190120500912186269058325195498330726549015111482291137076097307294855825441019378019727) (((165 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G005082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P02AtanH1_exact : hsum (-q11EdgeS005G005082P02AtanDown ^ 2) 1 5 = q11EdgeS005G005082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G005082P02AtanDown = N3.frac (-21582684207) (549755813888) := by simp only [q11EdgeS005G005082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21582684207 : Int) * (-21582684207 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (465812257579087218849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G005082P02AtanDown * q11EdgeS005G005082P02AtanDown) = N3.frac (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P02AtanDown ^ 2) = (q11EdgeS005G005082P02AtanDown * q11EdgeS005G005082P02AtanDown) := pow_two q11EdgeS005G005082P02AtanDown
  have hBridge8 : (q11EdgeS005G005082P02AtanDown ^ 2) = N3.frac (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P02AtanDown ^ 2)) = N3.frac (-465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P02AtanH1 = N3.frac (458479562190120500912186269058325195498330726549015111482291137076097307294855825441019378019727) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_da1639b059972fd3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P02AtanH2 = N3.frac (303342925263227218689358999682413086691434549462770617321233965802054299) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b1c672243e57d5b3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-465812257579087218849 : Int) * (303342925263227218689358999682413086691434549462770617321233965802054299 : Int) * (((55 * 2 ^ 312 : Nat) : Int) : Int) = (-141300852837508200789725208846505541114691058682335687006194451485903971942889242658794281851 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P02AtanDown ^ 2)) * q11EdgeS005G005082P02AtanH2) = N3.frac (-141300852837508200789725208846505541114691058682335687006194451485903971942889242658794281851) (((55 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 312 : Nat) : Int) + (-141300852837508200789725208846505541114691058682335687006194451485903971942889242658794281851 : Int) * 3) * (((165 * 2 ^ 312 : Nat) : Int) : Int) = (458479562190120500912186269058325195498330726549015111482291137076097307294855825441019378019727 : Int) * 3 * ((55 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G005082P02AtanDown ^ 2)) * q11EdgeS005G005082P02AtanH2)) = N3.frac (458479562190120500912186269058325195498330726549015111482291137076097307294855825441019378019727) (((165 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (458479562190120500912186269058325195498330726549015111482291137076097307294855825441019378019727 : Int) * ((165 * 2 ^ 312 : Nat) : Int) = (458479562190120500912186269058325195498330726549015111482291137076097307294855825441019378019727 : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G005082P02AtanDown ^ 2)) * q11EdgeS005G005082P02AtanH2)) = q11EdgeS005G005082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P02AtanDown ^ 2) 1 4 q11EdgeS005G005082P02AtanH2 q11EdgeS005G005082P02AtanH1 q11EdgeS005G005082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3b0f50c5fff4a20a : q11EdgeS005G005082P02AtanH0 = N3.frac (138623873344669349644489001132154892447855257287005972569422678336784651659687995226880032205056512604007731022717247579) (((55 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G005082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P02AtanH0_exact : hsum (-q11EdgeS005G005082P02AtanDown ^ 2) 0 6 = q11EdgeS005G005082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G005082P02AtanDown = N3.frac (-21582684207) (549755813888) := by simp only [q11EdgeS005G005082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21582684207 : Int) * (-21582684207 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (465812257579087218849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G005082P02AtanDown * q11EdgeS005G005082P02AtanDown) = N3.frac (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P02AtanDown ^ 2) = (q11EdgeS005G005082P02AtanDown * q11EdgeS005G005082P02AtanDown) := pow_two q11EdgeS005G005082P02AtanDown
  have hBridge8 : (q11EdgeS005G005082P02AtanDown ^ 2) = N3.frac (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P02AtanDown ^ 2)) = N3.frac (-465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P02AtanH0 = N3.frac (138623873344669349644489001132154892447855257287005972569422678336784651659687995226880032205056512604007731022717247579) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3b0f50c5fff4a20a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P02AtanH1 = N3.frac (458479562190120500912186269058325195498330726549015111482291137076097307294855825441019378019727) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_da1639b059972fd3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-465812257579087218849 : Int) * (458479562190120500912186269058325195498330726549015111482291137076097307294855825441019378019727 : Int) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (-71188466639217182733220020350628146025424945032399701755314446160288975982186125298185012138390451631599503162744741 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P02AtanDown ^ 2)) * q11EdgeS005G005082P02AtanH1) = N3.frac (-71188466639217182733220020350628146025424945032399701755314446160288975982186125298185012138390451631599503162744741) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 390 : Nat) : Int) + (-71188466639217182733220020350628146025424945032399701755314446160288975982186125298185012138390451631599503162744741 : Int) * 1) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (138623873344669349644489001132154892447855257287005972569422678336784651659687995226880032205056512604007731022717247579 : Int) * 1 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G005082P02AtanDown ^ 2)) * q11EdgeS005G005082P02AtanH1)) = N3.frac (138623873344669349644489001132154892447855257287005972569422678336784651659687995226880032205056512604007731022717247579) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (138623873344669349644489001132154892447855257287005972569422678336784651659687995226880032205056512604007731022717247579 : Int) * ((55 * 2 ^ 390 : Nat) : Int) = (138623873344669349644489001132154892447855257287005972569422678336784651659687995226880032205056512604007731022717247579 : Int) * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G005082P02AtanDown ^ 2)) * q11EdgeS005G005082P02AtanH1)) = q11EdgeS005G005082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P02AtanDown ^ 2) 0 5 q11EdgeS005G005082P02AtanH1 q11EdgeS005G005082P02AtanH0 q11EdgeS005G005082P02AtanH1_exact hBridge33
theorem q11EdgeS005G005082P02AtanP0_exact : (q11EdgeS005G005082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G005082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G005082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G005082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1bf9be36abfd0691 : q11EdgeS005G005082P02AtanP1 = N3.frac (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G005082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P02AtanP1_exact : (q11EdgeS005G005082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G005082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G005082P02AtanP1 = N3.frac (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1bf9be36abfd0691
  have hBridge2 : q11EdgeS005G005082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P02AtanDown = N3.frac (-21582684207) (549755813888) := by simp only [q11EdgeS005G005082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21582684207 : Int) * (-21582684207 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (465812257579087218849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G005082P02AtanDown * q11EdgeS005G005082P02AtanDown) = N3.frac (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P02AtanDown ^ 2) = (q11EdgeS005G005082P02AtanDown * q11EdgeS005G005082P02AtanDown) := pow_two q11EdgeS005G005082P02AtanDown
  have hBridge10 : (q11EdgeS005G005082P02AtanDown ^ 2) = N3.frac (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (465812257579087218849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (465812257579087218849 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P02AtanP0 * (q11EdgeS005G005082P02AtanDown ^ 2)) = N3.frac (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (465812257579087218849 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (465812257579087218849 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P02AtanP0 * (q11EdgeS005G005082P02AtanDown ^ 2)) = q11EdgeS005G005082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P02AtanDown ^ 2) 0 q11EdgeS005G005082P02AtanP0 q11EdgeS005G005082P02AtanP1 q11EdgeS005G005082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9db43dd529a0399c : q11EdgeS005G005082P02AtanP2 = N3.frac (216981059310925898159153271420269620884801) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G005082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P02AtanP2_exact : (q11EdgeS005G005082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G005082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G005082P02AtanP2 = N3.frac (216981059310925898159153271420269620884801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9db43dd529a0399c
  have hBridge2 : q11EdgeS005G005082P02AtanP1 = N3.frac (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1bf9be36abfd0691
  have hBridge3 : q11EdgeS005G005082P02AtanDown = N3.frac (-21582684207) (549755813888) := by simp only [q11EdgeS005G005082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21582684207 : Int) * (-21582684207 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (465812257579087218849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G005082P02AtanDown * q11EdgeS005G005082P02AtanDown) = N3.frac (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P02AtanDown ^ 2) = (q11EdgeS005G005082P02AtanDown * q11EdgeS005G005082P02AtanDown) := pow_two q11EdgeS005G005082P02AtanDown
  have hBridge10 : (q11EdgeS005G005082P02AtanDown ^ 2) = N3.frac (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (465812257579087218849 : Int) * (465812257579087218849 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (216981059310925898159153271420269620884801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P02AtanP1 * (q11EdgeS005G005082P02AtanDown ^ 2)) = N3.frac (216981059310925898159153271420269620884801) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (216981059310925898159153271420269620884801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (216981059310925898159153271420269620884801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P02AtanP1 * (q11EdgeS005G005082P02AtanDown ^ 2)) = q11EdgeS005G005082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P02AtanDown ^ 2) 1 q11EdgeS005G005082P02AtanP1 q11EdgeS005G005082P02AtanP2 q11EdgeS005G005082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1a09568872bdc830 : q11EdgeS005G005082P02AtanP3 = N3.frac (101072437089524215560541325293320864372367461809760017704814049) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G005082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P02AtanP3_exact : (q11EdgeS005G005082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G005082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G005082P02AtanP3 = N3.frac (101072437089524215560541325293320864372367461809760017704814049) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1a09568872bdc830
  have hBridge2 : q11EdgeS005G005082P02AtanP2 = N3.frac (216981059310925898159153271420269620884801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9db43dd529a0399c
  have hBridge3 : q11EdgeS005G005082P02AtanDown = N3.frac (-21582684207) (549755813888) := by simp only [q11EdgeS005G005082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21582684207 : Int) * (-21582684207 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (465812257579087218849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G005082P02AtanDown * q11EdgeS005G005082P02AtanDown) = N3.frac (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P02AtanDown ^ 2) = (q11EdgeS005G005082P02AtanDown * q11EdgeS005G005082P02AtanDown) := pow_two q11EdgeS005G005082P02AtanDown
  have hBridge10 : (q11EdgeS005G005082P02AtanDown ^ 2) = N3.frac (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (216981059310925898159153271420269620884801 : Int) * (465812257579087218849 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (101072437089524215560541325293320864372367461809760017704814049 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P02AtanP2 * (q11EdgeS005G005082P02AtanDown ^ 2)) = N3.frac (101072437089524215560541325293320864372367461809760017704814049) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (101072437089524215560541325293320864372367461809760017704814049 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (101072437089524215560541325293320864372367461809760017704814049 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P02AtanP2 * (q11EdgeS005G005082P02AtanDown ^ 2)) = q11EdgeS005G005082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P02AtanDown ^ 2) 2 q11EdgeS005G005082P02AtanP2 q11EdgeS005G005082P02AtanP3 q11EdgeS005G005082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b37b7481c0a11a62 : q11EdgeS005G005082P02AtanP4 = N3.frac (47080780099691542402873368898245224507525174323744621860714540906796360874112809601) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G005082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P02AtanP4_exact : (q11EdgeS005G005082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G005082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G005082P02AtanP4 = N3.frac (47080780099691542402873368898245224507525174323744621860714540906796360874112809601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b37b7481c0a11a62
  have hBridge2 : q11EdgeS005G005082P02AtanP3 = N3.frac (101072437089524215560541325293320864372367461809760017704814049) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1a09568872bdc830
  have hBridge3 : q11EdgeS005G005082P02AtanDown = N3.frac (-21582684207) (549755813888) := by simp only [q11EdgeS005G005082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21582684207 : Int) * (-21582684207 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (465812257579087218849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G005082P02AtanDown * q11EdgeS005G005082P02AtanDown) = N3.frac (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P02AtanDown ^ 2) = (q11EdgeS005G005082P02AtanDown * q11EdgeS005G005082P02AtanDown) := pow_two q11EdgeS005G005082P02AtanDown
  have hBridge10 : (q11EdgeS005G005082P02AtanDown ^ 2) = N3.frac (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (101072437089524215560541325293320864372367461809760017704814049 : Int) * (465812257579087218849 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (47080780099691542402873368898245224507525174323744621860714540906796360874112809601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P02AtanP3 * (q11EdgeS005G005082P02AtanDown ^ 2)) = N3.frac (47080780099691542402873368898245224507525174323744621860714540906796360874112809601) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47080780099691542402873368898245224507525174323744621860714540906796360874112809601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (47080780099691542402873368898245224507525174323744621860714540906796360874112809601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P02AtanP3 * (q11EdgeS005G005082P02AtanDown ^ 2)) = q11EdgeS005G005082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P02AtanDown ^ 2) 3 q11EdgeS005G005082P02AtanP3 q11EdgeS005G005082P02AtanP4 q11EdgeS005G005082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1fd5260adf494c34 : q11EdgeS005G005082P02AtanP5 = N3.frac (21930804466821880379665367504532305268934057272520299871542157349155990443767527853837224969128555369249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G005082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P02AtanP5_exact : (q11EdgeS005G005082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G005082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G005082P02AtanP5 = N3.frac (21930804466821880379665367504532305268934057272520299871542157349155990443767527853837224969128555369249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1fd5260adf494c34
  have hBridge2 : q11EdgeS005G005082P02AtanP4 = N3.frac (47080780099691542402873368898245224507525174323744621860714540906796360874112809601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b37b7481c0a11a62
  have hBridge3 : q11EdgeS005G005082P02AtanDown = N3.frac (-21582684207) (549755813888) := by simp only [q11EdgeS005G005082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21582684207 : Int) * (-21582684207 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (465812257579087218849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G005082P02AtanDown * q11EdgeS005G005082P02AtanDown) = N3.frac (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P02AtanDown ^ 2) = (q11EdgeS005G005082P02AtanDown * q11EdgeS005G005082P02AtanDown) := pow_two q11EdgeS005G005082P02AtanDown
  have hBridge10 : (q11EdgeS005G005082P02AtanDown ^ 2) = N3.frac (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47080780099691542402873368898245224507525174323744621860714540906796360874112809601 : Int) * (465812257579087218849 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (21930804466821880379665367504532305268934057272520299871542157349155990443767527853837224969128555369249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P02AtanP4 * (q11EdgeS005G005082P02AtanDown ^ 2)) = N3.frac (21930804466821880379665367504532305268934057272520299871542157349155990443767527853837224969128555369249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21930804466821880379665367504532305268934057272520299871542157349155990443767527853837224969128555369249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (21930804466821880379665367504532305268934057272520299871542157349155990443767527853837224969128555369249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P02AtanP4 * (q11EdgeS005G005082P02AtanDown ^ 2)) = q11EdgeS005G005082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P02AtanDown ^ 2) 4 q11EdgeS005G005082P02AtanP4 q11EdgeS005G005082P02AtanP5 q11EdgeS005G005082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a005365c73744941 : q11EdgeS005G005082P02AtanP6 = N3.frac (10215637539215830282449050744941628728218277262941637186201325310966328813662072476455642903861268079819940096920509667774401) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G005082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P02AtanP6_exact : (q11EdgeS005G005082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G005082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G005082P02AtanP6 = N3.frac (10215637539215830282449050744941628728218277262941637186201325310966328813662072476455642903861268079819940096920509667774401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a005365c73744941
  have hBridge2 : q11EdgeS005G005082P02AtanP5 = N3.frac (21930804466821880379665367504532305268934057272520299871542157349155990443767527853837224969128555369249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1fd5260adf494c34
  have hBridge3 : q11EdgeS005G005082P02AtanDown = N3.frac (-21582684207) (549755813888) := by simp only [q11EdgeS005G005082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21582684207 : Int) * (-21582684207 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (465812257579087218849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G005082P02AtanDown * q11EdgeS005G005082P02AtanDown) = N3.frac (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P02AtanDown ^ 2) = (q11EdgeS005G005082P02AtanDown * q11EdgeS005G005082P02AtanDown) := pow_two q11EdgeS005G005082P02AtanDown
  have hBridge10 : (q11EdgeS005G005082P02AtanDown ^ 2) = N3.frac (465812257579087218849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21930804466821880379665367504532305268934057272520299871542157349155990443767527853837224969128555369249 : Int) * (465812257579087218849 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (10215637539215830282449050744941628728218277262941637186201325310966328813662072476455642903861268079819940096920509667774401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P02AtanP5 * (q11EdgeS005G005082P02AtanDown ^ 2)) = N3.frac (10215637539215830282449050744941628728218277262941637186201325310966328813662072476455642903861268079819940096920509667774401) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10215637539215830282449050744941628728218277262941637186201325310966328813662072476455642903861268079819940096920509667774401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (10215637539215830282449050744941628728218277262941637186201325310966328813662072476455642903861268079819940096920509667774401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P02AtanP5 * (q11EdgeS005G005082P02AtanDown ^ 2)) = q11EdgeS005G005082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P02AtanDown ^ 2) 5 q11EdgeS005G005082P02AtanP5 q11EdgeS005G005082P02AtanP6 q11EdgeS005G005082P02AtanP5_exact hBridge19
def q11EdgeS005G005082P02AtanSeries : QI := ⟨((-11755104651599212044111909054271876317649659784309284779849283235453754440263674538850231670307480633741843627508036004595028062680632924119952179990819801 : Rat) / (715 * 2 ^ 507)), ((-11755104651326744952784313337260081968873217260125375101994028045973575639028202113662599325960438243446517813749817356446041195440538109311416105469545511 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS005G005082P02AtanShifted : QI := ⟨((17263928737562071116402321588691354173293580784773424274342473471712814144783928682192224944017967804027089124389559121661290886435141717565827985951426090310098520239479 : Rat) / (68187713623046875 * 2 ^ 507)), ((17263928737588055603137396244743604964148993234155974661941095056560649694211817862489675058210358074790318751293845067230466226760635445488963708859479843321062019961481 : Rat) / (68187713623046875 * 2 ^ 507))⟩
def q11EdgeS005G005082P02AtanPositive : QI := ⟨((17263928737562071116402321588691354173293580784773424274342473471712814144783928682192224944017967804027089124389559121661290886435141717565827985951426090310098520239479 : Rat) / (68187713623046875 * 2 ^ 507)), ((17263928737588055603137396244743604964148993234155974661941095056560649694211817862489675058210358074790318751293845067230466226760635445488963708859479843321062019961481 : Rat) / (68187713623046875 * 2 ^ 507))⟩
def q11EdgeS005G005082P02AtanValue : QI := ⟨((166098434705 : Rat) / 274877906944), ((332196869411 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_439e3285b51acf63 : q11EdgeS005G005082P02AtanSeries.lo = N3.frac (-11755104651599212044111909054271876317649659784309284779849283235453754440263674538850231670307480633741843627508036004595028062680632924119952179990819801) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G005082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3237385fb67a380b : q11EdgeS005G005082P02AtanSeries.hi = N3.frac (-11755104651326744952784313337260081968873217260125375101994028045973575639028202113662599325960438243446517813749817356446041195440538109311416105469545511) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G005082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P02AtanSeries_exact : atser q11EdgeS005G005082P02AtanRatio = q11EdgeS005G005082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G005082P02AtanRatio q11EdgeS005G005082P02AtanDown q11EdgeS005G005082P02AtanUp q11EdgeS005G005082P02AtanH0 q11EdgeS005G005082P02AtanP6 q11EdgeS005G005082P02AtanSeries
    q11EdgeS005G005082P02AtanDown_exact q11EdgeS005G005082P02AtanUp_exact q11EdgeS005G005082P02AtanH0_exact q11EdgeS005G005082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P02AtanDown = N3.frac (-21582684207) (549755813888) := by simp only [q11EdgeS005G005082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082P02AtanUp = N3.frac (-43165368413) (1099511627776) := by simp only [q11EdgeS005G005082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G005082P02AtanH0 = N3.frac (138623873344669349644489001132154892447855257287005972569422678336784651659687995226880032205056512604007731022717247579) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3b0f50c5fff4a20a
  have hBridge7 : q11EdgeS005G005082P02AtanP6 = N3.frac (10215637539215830282449050744941628728218277262941637186201325310966328813662072476455642903861268079819940096920509667774401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a005365c73744941
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-21582684207 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G005082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (-21582684207 : Int) * (138623873344669349644489001132154892447855257287005972569422678336784651659687995226880032205056512604007731022717247579 : Int) * (((55 * 2 ^ 429 : Nat) : Int) : Int) = (-2991875281949163440209073829320164517112109232470185470488754050846963128535544433130675052955724580121014101249903497549792284853 : Int) * 549755813888 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G005082P02AtanDown * q11EdgeS005G005082P02AtanH0) = N3.frac (-2991875281949163440209073829320164517112109232470185470488754050846963128535544433130675052955724580121014101249903497549792284853) (((55 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G005082P02AtanDown) = N3.frac (21582684207) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-21582684207) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (21582684207 : Int) * (10215637539215830282449050744941628728218277262941637186201325310966328813662072476455642903861268079819940096920509667774401 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (220480878982069843401405476794993275489374107931637659261351262111462348795393457472488583437198209905323036533492333341065381301585007 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G005082P02AtanDown) * q11EdgeS005G005082P02AtanP6) = N3.frac (220480878982069843401405476794993275489374107931637659261351262111462348795393457472488583437198209905323036533492333341065381301585007) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (220480878982069843401405476794993275489374107931637659261351262111462348795393457472488583437198209905323036533492333341065381301585007 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (220480878982069843401405476794993275489374107931637659261351262111462348795393457472488583437198209905323036533492333341065381301585007 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G005082P02AtanDown) * q11EdgeS005G005082P02AtanP6) / (13 : Rat)) = N3.frac (220480878982069843401405476794993275489374107931637659261351262111462348795393457472488583437198209905323036533492333341065381301585007) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt33 : ((-2991875281949163440209073829320164517112109232470185470488754050846963128535544433130675052955724580121014101249903497549792284853 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (220480878982069843401405476794993275489374107931637659261351262111462348795393457472488583437198209905323036533492333341065381301585007 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (-11755104651599212044111909054271876317649659784309284779849283235453754440263674538850231670307480633741843627508036004595028062680632924119952179990819801 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G005082P02AtanDown * q11EdgeS005G005082P02AtanH0) - (((-q11EdgeS005G005082P02AtanDown) * q11EdgeS005G005082P02AtanP6) / (13 : Rat))) = N3.frac (-11755104651599212044111909054271876317649659784309284779849283235453754440263674538850231670307480633741843627508036004595028062680632924119952179990819801) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt38 : ((-2991875281949163440209073829320164517112109232470185470488754050846963128535544433130675052955724580121014101249903497549792284853 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (220480878982069843401405476794993275489374107931637659261351262111462348795393457472488583437198209905323036533492333341065381301585007 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (-11755104651599212019859012366244193543495057336860024476018131362973611921515035706589373302814200311768099449416232915009494043996476256602760236816469031 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G005082P02AtanDown * q11EdgeS005G005082P02AtanH0) + (((-q11EdgeS005G005082P02AtanDown) * q11EdgeS005G005082P02AtanP6) / (13 : Rat))) = N3.frac (-11755104651599212019859012366244193543495057336860024476018131362973611921515035706589373302814200311768099449416232915009494043996476256602760236816469031) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-43165368413 : Int) * 549755813888 - (-21582684207 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G005082P02AtanUp - q11EdgeS005G005082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt48 : ((-11755104651599212019859012366244193543495057336860024476018131362973611921515035706589373302814200311768099449416232915009494043996476256602760236816469031 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 507 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (-11755104651326744952784313337260081968873217260125375101994028045973575639028202113662599325960438243446517813749817356446041195440538109311416105469545511 : Int) * ((715 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G005082P02AtanDown * q11EdgeS005G005082P02AtanH0) + (((-q11EdgeS005G005082P02AtanDown) * q11EdgeS005G005082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G005082P02AtanUp - q11EdgeS005G005082P02AtanDown)) = N3.frac (-11755104651326744952784313337260081968873217260125375101994028045973575639028202113662599325960438243446517813749817356446041195440538109311416105469545511) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G005082P02AtanSeries.lo = N3.frac (-11755104651599212044111909054271876317649659784309284779849283235453754440263674538850231670307480633741843627508036004595028062680632924119952179990819801) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_439e3285b51acf63
  have hBridge53 : q11EdgeS005G005082P02AtanSeries.hi = N3.frac (-11755104651326744952784313337260081968873217260125375101994028045973575639028202113662599325960438243446517813749817356446041195440538109311416105469545511) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3237385fb67a380b
  have hInt54 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt56 : (-11755104651599212044111909054271876317649659784309284779849283235453754440263674538850231670307480633741843627508036004595028062680632924119952179990819801 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (-11755104651599212044111909054271876317649659784309284779849283235453754440263674538850231670307480633741843627508036004595028062680632924119952179990819801 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G005082P02AtanDown * q11EdgeS005G005082P02AtanH0) - (((-q11EdgeS005G005082P02AtanDown) * q11EdgeS005G005082P02AtanP6) / (13 : Rat))) = q11EdgeS005G005082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt60 : (-11755104651326744952784313337260081968873217260125375101994028045973575639028202113662599325960438243446517813749817356446041195440538109311416105469545511 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (-11755104651326744952784313337260081968873217260125375101994028045973575639028202113662599325960438243446517813749817356446041195440538109311416105469545511 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G005082P02AtanDown * q11EdgeS005G005082P02AtanH0) + (((-q11EdgeS005G005082P02AtanDown) * q11EdgeS005G005082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G005082P02AtanUp - q11EdgeS005G005082P02AtanDown)) = q11EdgeS005G005082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_38dd60537302a839 : q11EdgeS005G005082P02AtanShifted.lo = N3.frac (17263928737562071116402321588691354173293580784773424274342473471712814144783928682192224944017967804027089124389559121661290886435141717565827985951426090310098520239479) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G005082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6ed687db2accbb81 : q11EdgeS005G005082P02AtanShifted.hi = N3.frac (17263928737588055603137396244743604964148993234155974661941095056560649694211817862489675058210358074790318751293845067230466226760635445488963708859479843321062019961481) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G005082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P02AtanShifted_exact : atanS q11EdgeS005G005082P02AtanReduced = q11EdgeS005G005082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G005082P02AtanReduced q11EdgeS005G005082P02AtanRatio q11EdgeS005G005082P02AtanIndex q11EdgeS005G005082P02AtanSeries q11EdgeS005G005082P02AtanShifted
    q11EdgeS005G005082P02AtanIndex_exact q11EdgeS005G005082P02AtanRatio_exact q11EdgeS005G005082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G005082P02AtanSeries.lo = N3.frac (-11755104651599212044111909054271876317649659784309284779849283235453754440263674538850231670307480633741843627508036004595028062680632924119952179990819801) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_439e3285b51acf63
  have hBridge9 : q11EdgeS005G005082P02AtanSeries.hi = N3.frac (-11755104651326744952784313337260081968873217260125375101994028045973575639028202113662599325960438243446517813749817356446041195440538109311416105469545511) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3237385fb67a380b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((643501108793284386802 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (-11755104651599212044111909054271876317649659784309284779849283235453754440263674538850231670307480633741843627508036004595028062680632924119952179990819801 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) = (17263928737562071116402321588691354173293580784773424274342473471712814144783928682192224944017967804027089124389559121661290886435141717565827985951426090310098520239479 : Int) * 1000000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G005082P02AtanSeries.lo) = N3.frac (17263928737562071116402321588691354173293580784773424274342473471712814144783928682192224944017967804027089124389559121661290886435141717565827985951426090310098520239479) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((643501108793284386803 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (-11755104651326744952784313337260081968873217260125375101994028045973575639028202113662599325960438243446517813749817356446041195440538109311416105469545511 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) = (17263928737588055603137396244743604964148993234155974661941095056560649694211817862489675058210358074790318751293845067230466226760635445488963708859479843321062019961481 : Int) * 1000000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G005082P02AtanSeries.hi) = N3.frac (17263928737588055603137396244743604964148993234155974661941095056560649694211817862489675058210358074790318751293845067230466226760635445488963708859479843321062019961481) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G005082P02AtanShifted.lo = N3.frac (17263928737562071116402321588691354173293580784773424274342473471712814144783928682192224944017967804027089124389559121661290886435141717565827985951426090310098520239479) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_38dd60537302a839
  have hBridge21 : q11EdgeS005G005082P02AtanShifted.hi = N3.frac (17263928737588055603137396244743604964148993234155974661941095056560649694211817862489675058210358074790318751293845067230466226760635445488963708859479843321062019961481) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6ed687db2accbb81
  have hInt22 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (17263928737562071116402321588691354173293580784773424274342473471712814144783928682192224944017967804027089124389559121661290886435141717565827985951426090310098520239479 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) = (17263928737562071116402321588691354173293580784773424274342473471712814144783928682192224944017967804027089124389559121661290886435141717565827985951426090310098520239479 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G005082P02AtanSeries.lo) = q11EdgeS005G005082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (17263928737588055603137396244743604964148993234155974661941095056560649694211817862489675058210358074790318751293845067230466226760635445488963708859479843321062019961481 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) = (17263928737588055603137396244743604964148993234155974661941095056560649694211817862489675058210358074790318751293845067230466226760635445488963708859479843321062019961481 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G005082P02AtanSeries.hi) = q11EdgeS005G005082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G005082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5546121030d43318 : q11EdgeS005G005082P02AtanPositive.lo = N3.frac (17263928737562071116402321588691354173293580784773424274342473471712814144783928682192224944017967804027089124389559121661290886435141717565827985951426090310098520239479) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G005082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bab6096e4efde6ff : q11EdgeS005G005082P02AtanPositive.hi = N3.frac (17263928737588055603137396244743604964148993234155974661941095056560649694211817862489675058210358074790318751293845067230466226760635445488963708859479843321062019961481) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G005082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P02AtanPositive_exact : atanP q11EdgeS005G005082P02AtanMagnitude = q11EdgeS005G005082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G005082P02AtanMagnitude q11EdgeS005G005082P02AtanReduced q11EdgeS005G005082P02AtanShifted q11EdgeS005G005082P02AtanPositive
    q11EdgeS005G005082P02AtanReduced_exact q11EdgeS005G005082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P02AtanMagnitude = N3.frac (279604456225730138101) (404981560470000000000) := by simp only [q11EdgeS005G005082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (279604456225730138101 : Int) * 1 ≤ (1 : Int) * 404981560470000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G005082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082P02AtanShifted.lo = N3.frac (17263928737562071116402321588691354173293580784773424274342473471712814144783928682192224944017967804027089124389559121661290886435141717565827985951426090310098520239479) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_38dd60537302a839
  have hBridge10 : q11EdgeS005G005082P02AtanShifted.hi = N3.frac (17263928737588055603137396244743604964148993234155974661941095056560649694211817862489675058210358074790318751293845067230466226760635445488963708859479843321062019961481) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6ed687db2accbb81
  have hBridge11 : q11EdgeS005G005082P02AtanPositive.lo = N3.frac (17263928737562071116402321588691354173293580784773424274342473471712814144783928682192224944017967804027089124389559121661290886435141717565827985951426090310098520239479) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5546121030d43318
  have hBridge12 : q11EdgeS005G005082P02AtanPositive.hi = N3.frac (17263928737588055603137396244743604964148993234155974661941095056560649694211817862489675058210358074790318751293845067230466226760635445488963708859479843321062019961481) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bab6096e4efde6ff
  have hInt13 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt14 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt15 : (17263928737562071116402321588691354173293580784773424274342473471712814144783928682192224944017967804027089124389559121661290886435141717565827985951426090310098520239479 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) = (17263928737562071116402321588691354173293580784773424274342473471712814144783928682192224944017967804027089124389559121661290886435141717565827985951426090310098520239479 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G005082P02AtanShifted.lo = q11EdgeS005G005082P02AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : (((68187713623046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt19 : (17263928737588055603137396244743604964148993234155974661941095056560649694211817862489675058210358074790318751293845067230466226760635445488963708859479843321062019961481 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) = (17263928737588055603137396244743604964148993234155974661941095056560649694211817862489675058210358074790318751293845067230466226760635445488963708859479843321062019961481 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G005082P02AtanShifted.hi = q11EdgeS005G005082P02AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G005082P02AtanValue_exact : atanI q11EdgeS005G005082P02AtanArgument = q11EdgeS005G005082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G005082P02AtanArgument q11EdgeS005G005082P02AtanMagnitude q11EdgeS005G005082P02AtanPositive q11EdgeS005G005082P02AtanValue
    q11EdgeS005G005082P02AtanMagnitude_exact q11EdgeS005G005082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P02AtanArgument = N3.frac (279604456225730138101) (404981560470000000000) := by simp only [q11EdgeS005G005082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 404981560470000000000 ≤ (279604456225730138101 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G005082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082P02AtanPositive.lo = N3.frac (17263928737562071116402321588691354173293580784773424274342473471712814144783928682192224944017967804027089124389559121661290886435141717565827985951426090310098520239479) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5546121030d43318
  have hBridge10 : q11EdgeS005G005082P02AtanPositive.hi = N3.frac (17263928737588055603137396244743604964148993234155974661941095056560649694211817862489675058210358074790318751293845067230466226760635445488963708859479843321062019961481) (((68187713623046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bab6096e4efde6ff
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (664393738820 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) ≤ (17263928737562071116402321588691354173293580784773424274342473471712814144783928682192224944017967804027089124389559121661290886435141717565827985951426090310098520239479 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10470528023199448594592324785851911383200798008836130987447399902479285551924371690769986564306480153803588338147806023376528215677495366121343232772004599438436628168704 rfl
  have hInt13 : (17263928737562071116402321588691354173293580784773424274342473471712814144783928682192224944017967804027089124389559121661290886435141717565827985951426090310098520239479 : Int) * 1099511627776 < ((664393738820 : Int)+1) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18099714709292512307012053061215146647010372192833684985215604592012116601754123264571054890930598366251147735475307389362611657739351021001824457979995400561563371831295 rfl
  have hBridge14 : (rdn q11EdgeS005G005082P02AtanPositive.lo) = N3.frac (664393738820) 1099511627776 := root129_rdn_cert (664393738820 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((664393738822 : Int)-1) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) < (17263928737588055603137396244743604964148993234155974661941095056560649694211817862489675058210358074790318751293845067230466226760635445488963708859479843321062019961481 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10470530597713302441881544100802731033452810606066457504676957629805621558833599653261051348213390598149456028248005861879770801906071483806849895210343352898579129696255 rfl
  have hInt17 : (17263928737588055603137396244743604964148993234155974661941095056560649694211817862489675058210358074790318751293845067230466226760635445488963708859479843321062019961481 : Int) * 1099511627776 ≤ (664393738822 : Int) * ((68187713623046875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18099712134778658459722833746264326996758359595603358467986046864685780594844895302079990107023687921905280045375107550859369071510774903316317795541656647101420870303744 rfl
  have hBridge18 : (rup q11EdgeS005G005082P02AtanPositive.hi) = N3.frac (664393738822) 1099511627776 := root129_rup_cert (664393738822 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G005082P02AtanValue.lo = N3.frac (166098434705) (274877906944) := by simp only [q11EdgeS005G005082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G005082P02AtanValue.hi = N3.frac (332196869411) (549755813888) := by simp only [q11EdgeS005G005082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (664393738820 : Int) * 274877906944 = (166098434705 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G005082P02AtanPositive.lo) = q11EdgeS005G005082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (664393738822 : Int) * 549755813888 = (332196869411 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G005082P02AtanPositive.hi) = q11EdgeS005G005082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G005082P02 : EV := ⟨⟨((42694754157 : Rat) / 274877906944), ((21347377079 : Rat) / 137438953472)⟩, ⟨((709735798449 : Rat) / 2199023255552), ((709735798451 : Rat) / 2199023255552)⟩, ⟨((166098434705 : Rat) / 274877906944), ((332196869411 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G005082P02AtU_exact : edge q11EdgeS005G005082P02U q11EdgeS005G005082Y = q11EdgeS005G005082P02 := by
  refine q11Edge082_exact q11EdgeS005G005082P02U q11EdgeS005G005082Y q11EdgeS005G005082P02LogArgument q11EdgeS005G005082P02AtanArgument q11EdgeS005G005082P02LogValue q11EdgeS005G005082P02AtanValue q11EdgeS005G005082P02
    q11EdgeS005G005082P02LogArgument_exact q11EdgeS005G005082P02AtanArgument_exact q11EdgeS005G005082P02LogValue_exact q11EdgeS005G005082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P02U = N3.frac (279604456225730138101) (356375797868763245000) := by simp only [q11EdgeS005G005082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 356375797868763245000 ≤ (279604456225730138101 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G005082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (71275159573752649 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 71275159573752649 ≤ (80996312094000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G005082P02LogValue.lo = N3.frac (709735798449) (1099511627776) := by simp only [q11EdgeS005G005082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G005082P02LogValue.hi = N3.frac (709735798451) (1099511627776) := by simp only [q11EdgeS005G005082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (709735798449 : Int) * (2199023255552 : Int) = (709735798449 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P02LogValue.lo) = N3.frac (709735798449) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (709735798451 : Int) * (2199023255552 : Int) = (709735798451 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P02LogValue.hi) = N3.frac (709735798451) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G005082P02AtanValue.lo = N3.frac (166098434705) (274877906944) := by simp only [q11EdgeS005G005082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G005082P02AtanValue.hi = N3.frac (332196869411) (549755813888) := by simp only [q11EdgeS005G005082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((709735798449 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1489287457103 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P02LogValue.lo) - (1 : Rat)) = N3.frac (-1489287457103) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (279604456225730138101 : Int) * (-1489287457103 : Int) * (783678667229309254267819786240000 : Int) = (-416411409607084714331947303381403 : Int) * 356375797868763245000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P02LogValue.lo) - (1 : Rat))) = N3.frac (-416411409607084714331947303381403) (783678667229309254267819786240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (153062239693224463724183552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (80996312094000000 : Int) * (166098434705 : Int) * (153062239693224463724183552 : Int) = (105104380122586412673984375 : Int) * 71275159573752649 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G005082Y * q11EdgeS005G005082P02AtanValue.lo) = N3.frac (105104380122586412673984375) (153062239693224463724183552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (153062239693224463724183552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-416411409607084714331947303381403 : Int) * 153062239693224463724183552 + (105104380122586412673984375 : Int) * 783678667229309254267819786240000) * (783678667229309254267819786240000 : Int) = (121723016620557718558852696618597 : Int) * 783678667229309254267819786240000 * 153062239693224463724183552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P02AtanValue.lo)) = N3.frac (121723016620557718558852696618597) (783678667229309254267819786240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((709735798451 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1489287457101 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P02LogValue.hi) - (1 : Rat)) = N3.frac (-1489287457101) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (279604456225730138101 : Int) * (-1489287457101 : Int) * (783678667229309254267819786240000 : Int) = (-416411409606525505419495843105201 : Int) * 356375797868763245000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P02LogValue.hi) - (1 : Rat))) = N3.frac (-416411409606525505419495843105201) (783678667229309254267819786240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (306124479386448927448367104 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (80996312094000000 : Int) * (332196869411 : Int) * (306124479386448927448367104 : Int) = (210208760245805609036203125 : Int) * 71275159573752649 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G005082Y * q11EdgeS005G005082P02AtanValue.hi) = N3.frac (210208760245805609036203125) (306124479386448927448367104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (306124479386448927448367104 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-416411409606525505419495843105201 : Int) * 306124479386448927448367104 + (210208760245805609036203125 : Int) * 783678667229309254267819786240000) * (783678667229309254267819786240000 : Int) = (121723016622736853713184156894799 : Int) * 783678667229309254267819786240000 * 306124479386448927448367104 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P02AtanValue.hi)) = N3.frac (121723016622736853713184156894799) (783678667229309254267819786240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (783678667229309254267819786240000 : Nat) := by decide +kernel
  have hInt79 : (170779016628 : Int) * 783678667229309254267819786240000 ≤ (121723016620557718558852696618597 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (121723016620557718558852696618597 : Int) * 1099511627776 < ((170779016628 : Int)+1) * 783678667229309254267819786240000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P02AtanValue.lo))) = N3.frac (170779016628) 1099511627776 := root129_rdn_cert (170779016628 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (783678667229309254267819786240000 : Nat) := by decide +kernel
  have hInt83 : ((170779016632 : Int)-1) * 783678667229309254267819786240000 < (121723016622736853713184156894799 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (121723016622736853713184156894799 : Int) * 1099511627776 ≤ (170779016632 : Int) * 783678667229309254267819786240000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P02AtanValue.hi))) = N3.frac (170779016632) 1099511627776 := root129_rup_cert (170779016632 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G005082P02.g.lo = N3.frac (42694754157) (274877906944) := by simp only [q11EdgeS005G005082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (170779016628 : Int) * 274877906944 = (42694754157 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P02AtanValue.lo))) = q11EdgeS005G005082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G005082P02.g.hi = N3.frac (21347377079) (137438953472) := by simp only [q11EdgeS005G005082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (170779016632 : Int) * 137438953472 = (21347377079 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P02AtanValue.hi))) = q11EdgeS005G005082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G005082P02.l.lo = N3.frac (709735798449) (2199023255552) := by simp only [q11EdgeS005G005082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (709735798449 : Int) * 2199023255552 = (709735798449 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P02LogValue.lo) = q11EdgeS005G005082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G005082P02.l.hi = N3.frac (709735798451) (2199023255552) := by simp only [q11EdgeS005G005082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (709735798451 : Int) * 2199023255552 = (709735798451 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P02LogValue.hi) = q11EdgeS005G005082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G005082P02.a.lo = N3.frac (166098434705) (274877906944) := by simp only [q11EdgeS005G005082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (166098434705 : Int) * 274877906944 = (166098434705 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G005082P02AtanValue.lo = q11EdgeS005G005082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G005082P02.a.hi = N3.frac (332196869411) (549755813888) := by simp only [q11EdgeS005G005082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (332196869411 : Int) * 549755813888 = (332196869411 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G005082P02AtanValue.hi = q11EdgeS005G005082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G005082P02_exact : edge (q11EdgeS005G005082X - pinnedEdge 2) q11EdgeS005G005082Y = q11EdgeS005G005082P02 := by
  rw [q11EdgeS005G005082P02U_exact]
  exact q11EdgeS005G005082P02AtU_exact

end Li2Lean.P0.Q11Data
end
