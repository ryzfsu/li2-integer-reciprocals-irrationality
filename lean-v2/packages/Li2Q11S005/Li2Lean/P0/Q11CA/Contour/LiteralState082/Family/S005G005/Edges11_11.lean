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

def q11EdgeS005G005082F02U : Rat := ((1348731849832019873101 : Rat) / 356375797868763245000)
def q11EdgeS005G005082F02LogArgument : Rat := ((1983087667072018472017671256733004143356201 : Rat) / 127003709306597597437112105862930025000000)
def q11EdgeS005G005082F02AtanArgument : Rat := ((1348731849832019873101 : Rat) / 404981560470000000000)
theorem q11EdgeS005G005082F02U_exact : q11EdgeS005G005082X + frequencyEdge 2 = q11EdgeS005G005082F02U := by
  have hBridge1 : q11EdgeS005G005082X = N3.frac (457792355160111760601) (356375797868763245000) := by simp only [q11EdgeS005G005082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((457792355160111760601 : Int) * 2 + (5 : Int) * 356375797868763245000) * (356375797868763245000 : Int) = (1348731849832019873101 : Int) * 356375797868763245000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G005082X + frequencyEdge 2) = N3.frac (1348731849832019873101) (356375797868763245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G005082F02U = N3.frac (1348731849832019873101) (356375797868763245000) := by simp only [q11EdgeS005G005082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1348731849832019873101 : Int) * 356375797868763245000 = (1348731849832019873101 : Int) * 356375797868763245000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G005082X + frequencyEdge 2) = q11EdgeS005G005082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G005082F02LogArgument_exact : q11EdgeS005G005082F02U ^ 2 + q11EdgeS005G005082Y ^ 2 = q11EdgeS005G005082F02LogArgument := by
  have hBridge1 : q11EdgeS005G005082F02U = N3.frac (1348731849832019873101) (356375797868763245000) := by simp only [q11EdgeS005G005082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1348731849832019873101 : Int) * (1348731849832019873101 : Int) * (127003709306597597437112105862930025000000 : Int) = (1819077602751302205396771256733004143356201 : Int) * 356375797868763245000 * 356375797868763245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F02U * q11EdgeS005G005082F02U) = N3.frac (1819077602751302205396771256733004143356201) (127003709306597597437112105862930025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F02U ^ 2) = (q11EdgeS005G005082F02U * q11EdgeS005G005082F02U) := pow_two q11EdgeS005G005082F02U
  have hBridge8 : (q11EdgeS005G005082F02U ^ 2) = N3.frac (1819077602751302205396771256733004143356201) (127003709306597597437112105862930025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1819077602751302205396771256733004143356201 : Int) * 5080148372263903897484484234517201 + (6560402572828650664836000000000000 : Int) * 127003709306597597437112105862930025000000) * (127003709306597597437112105862930025000000 : Int) = (1983087667072018472017671256733004143356201 : Int) * 127003709306597597437112105862930025000000 * 5080148372263903897484484234517201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G005082F02U ^ 2) + (q11EdgeS005G005082Y ^ 2)) = N3.frac (1983087667072018472017671256733004143356201) (127003709306597597437112105862930025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G005082F02LogArgument = N3.frac (1983087667072018472017671256733004143356201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1983087667072018472017671256733004143356201 : Int) * 127003709306597597437112105862930025000000 = (1983087667072018472017671256733004143356201 : Int) * 127003709306597597437112105862930025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G005082F02U ^ 2) + (q11EdgeS005G005082Y ^ 2)) = q11EdgeS005G005082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G005082F02AtanArgument_exact : q11EdgeS005G005082F02U / q11EdgeS005G005082Y = q11EdgeS005G005082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G005082F02U = N3.frac (1348731849832019873101) (356375797868763245000) := by simp only [q11EdgeS005G005082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082Y = N3.frac (80996312094000000) (71275159573752649) := by simp only [q11EdgeS005G005082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (80996312094000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1348731849832019873101 : Int) * 71275159573752649 * (404981560470000000000 : Int) = (1348731849832019873101 : Int) * 356375797868763245000 * (80996312094000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F02U / q11EdgeS005G005082Y) = N3.frac (1348731849832019873101) (404981560470000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G005082F02AtanArgument = N3.frac (1348731849832019873101) (404981560470000000000) := by simp only [q11EdgeS005G005082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1348731849832019873101 : Int) * 404981560470000000000 = (1348731849832019873101 : Int) * 404981560470000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G005082F02U / q11EdgeS005G005082Y) = q11EdgeS005G005082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G005082F02LogK : Int := 4
def q11EdgeS005G005082F02LogDown : Rat := ((1073013910749 : Rat) / 1099511627776)
def q11EdgeS005G005082F02LogUp : Rat := ((536506955375 : Rat) / 549755813888)
def q11EdgeS005G005082F02LogY : Rat := ((-26497717027 : Rat) / 2172525538525)
theorem q11EdgeS005G005082F02LogK_exact : logRed q11EdgeS005G005082F02LogArgument = q11EdgeS005G005082F02LogK := by
  have hBridge1 : q11EdgeS005G005082F02LogArgument = N3.frac (1983087667072018472017671256733004143356201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (127003709306597597437112105862930025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (43393119641973564217334488805190382083801 : Int) * 1983087667072018472017671256733004143356201 + (-677557851401337637689160124521514268390647 : Int) * 127003709306597597437112105862930025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G005082F02LogArgument.num = (1983087667072018472017671256733004143356201 : Int) ∧ q11EdgeS005G005082F02LogArgument.den = (127003709306597597437112105862930025000000 : Nat) := N3.canonical hInt2 (43393119641973564217334488805190382083801) (-677557851401337637689160124521514268390647) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1983087667072018472017671256733004143356201 := by decide +kernel
  have hInt6 : (1983087667072018472017671256733004143356201 : Nat) < 2 ^ (140 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1983087667072018472017671256733004143356201 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 127003709306597597437112105862930025000000 := by decide +kernel
  have hInt9 : (127003709306597597437112105862930025000000 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 127003709306597597437112105862930025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2032059348905561558993793693806880400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1983087667072018472017671256733004143356201 : Int) * 1 * (2032059348905561558993793693806880400000000 : Int) = (1983087667072018472017671256733004143356201 : Int) * 127003709306597597437112105862930025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082F02LogArgument / pow2z (4 : Int)) = N3.frac (1983087667072018472017671256733004143356201) (2032059348905561558993793693806880400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2032059348905561558993793693806880400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1983087667072018472017671256733004143356201 : Int) * 3 ≤ (4 : Int) * 2032059348905561558993793693806880400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G005082F02LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (2032059348905561558993793693806880400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 2032059348905561558993793693806880400000000 ≤ (1983087667072018472017671256733004143356201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G005082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 136 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G005082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G005082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1983087667072018472017671256733004143356201 : Int) - (Nat.log2 127003709306597597437112105862930025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G005082F02LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G005082F02LogDown_exact : rdn (q11EdgeS005G005082F02LogArgument / pow2z q11EdgeS005G005082F02LogK) = q11EdgeS005G005082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G005082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G005082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G005082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F02LogArgument = N3.frac (1983087667072018472017671256733004143356201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2032059348905561558993793693806880400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1983087667072018472017671256733004143356201 : Int) * 1 * (2032059348905561558993793693806880400000000 : Int) = (1983087667072018472017671256733004143356201 : Int) * 127003709306597597437112105862930025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F02LogArgument / pow2z q11EdgeS005G005082F02LogK) = N3.frac (1983087667072018472017671256733004143356201) (2032059348905561558993793693806880400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2032059348905561558993793693806880400000000 : Nat) := by decide +kernel
  have hInt17 : (1073013910749 : Int) * 2032059348905561558993793693806880400000000 ≤ (1983087667072018472017671256733004143356201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1983087667072018472017671256733004143356201 : Int) * 1099511627776 < ((1073013910749 : Int)+1) * 2032059348905561558993793693806880400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G005082F02LogArgument / pow2z q11EdgeS005G005082F02LogK)) = N3.frac (1073013910749) 1099511627776 := root129_rdn_cert (1073013910749 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G005082F02LogDown = N3.frac (1073013910749) (1099511627776) := by simp only [q11EdgeS005G005082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1073013910749 : Int) * 1099511627776 = (1073013910749 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G005082F02LogArgument / pow2z q11EdgeS005G005082F02LogK)) = q11EdgeS005G005082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G005082F02LogUp_exact : rup (q11EdgeS005G005082F02LogArgument / pow2z q11EdgeS005G005082F02LogK) = q11EdgeS005G005082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G005082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G005082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G005082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F02LogArgument = N3.frac (1983087667072018472017671256733004143356201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2032059348905561558993793693806880400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1983087667072018472017671256733004143356201 : Int) * 1 * (2032059348905561558993793693806880400000000 : Int) = (1983087667072018472017671256733004143356201 : Int) * 127003709306597597437112105862930025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F02LogArgument / pow2z q11EdgeS005G005082F02LogK) = N3.frac (1983087667072018472017671256733004143356201) (2032059348905561558993793693806880400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2032059348905561558993793693806880400000000 : Nat) := by decide +kernel
  have hInt17 : ((1073013910750 : Int)-1) * 2032059348905561558993793693806880400000000 < (1983087667072018472017671256733004143356201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1983087667072018472017671256733004143356201 : Int) * 1099511627776 ≤ (1073013910750 : Int) * 2032059348905561558993793693806880400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G005082F02LogArgument / pow2z q11EdgeS005G005082F02LogK)) = N3.frac (1073013910750) 1099511627776 := root129_rup_cert (1073013910750 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G005082F02LogUp = N3.frac (536506955375) (549755813888) := by simp only [q11EdgeS005G005082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1073013910750 : Int) * 549755813888 = (536506955375 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G005082F02LogArgument / pow2z q11EdgeS005G005082F02LogK)) = q11EdgeS005G005082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G005082F02LogY_exact : logCoordinate q11EdgeS005G005082F02LogDown = q11EdgeS005G005082F02LogY := by
  have hBridge1 : q11EdgeS005G005082F02LogDown = N3.frac (1073013910749) (1099511627776) := by simp only [q11EdgeS005G005082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1073013910749 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-26497717027 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G005082F02LogDown - (1 : Rat)) = N3.frac (-26497717027) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1073013910749 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2172525538525 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G005082F02LogDown + (1 : Rat)) = N3.frac (2172525538525) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2172525538525 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2172525538525 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-26497717027 : Int) * 1099511627776 * (2172525538525 : Int) = (-26497717027 : Int) * 1099511627776 * (2172525538525 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G005082F02LogDown - (1 : Rat)) / (q11EdgeS005G005082F02LogDown + (1 : Rat))) = N3.frac (-26497717027) (2172525538525) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G005082F02LogDown = ((q11EdgeS005G005082F02LogDown - (1 : Rat)) / (q11EdgeS005G005082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G005082F02LogDown = N3.frac (-26497717027) (2172525538525) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G005082F02LogY = N3.frac (-26497717027) (2172525538525) := by simp only [q11EdgeS005G005082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2172525538525 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2172525538525 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-26497717027 : Int) * 2172525538525 = (-26497717027 : Int) * 2172525538525 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G005082F02LogDown = q11EdgeS005G005082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G005082F02LogH0 : Rat := ((1623318264455999440749257608654618351682105166811740050305927906047619087796559878545436962555206562739052869571047688871106012 : Rat) / 1623237766141961536909512400503371800595099544250619975118464789611933953872603822661446551176935197852168184174823760986328125)
def q11EdgeS005G005082F02LogH1 : Rat := ((114648893809608027396920701533588748574034883675533967240237988352561490407050017608338213736792107303 : Rat) / 343915981533624096764428168066123623214839878190686406183531657255478357364566871616585823516845703125)
def q11EdgeS005G005082F02LogH2 : Rat := ((14574669738184067230629104562788136744152741798497263113561286796526836958432 : Rat) / 72865605286743899857219745869195502111638733228204598603267546334475830078125)
def q11EdgeS005G005082F02LogH3 : Rat := ((2205692712349476233880037530044588222125026460682783 : Rat) / 15438062546926071417825019874061573462890433739453125)
def q11EdgeS005G005082F02LogH4 : Rat := ((51924858532045540542400436 : Rat) / 467266854338790784658386875)
def q11EdgeS005G005082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G005082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G005082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G005082F02LogP1 : Rat := ((702129007642965718729 : Rat) / 4719867215543341259175625)
def q11EdgeS005G005082F02LogP2 : Rat := ((492985143373695812665873059666699541375441 : Rat) / 22277146532360853416774920453191303698254594140625)
def q11EdgeS005G005082F02LogP3 : Rat := ((346139169499698217899134914195562313292171575324842095794334489 : Rat) / 105145173573945021438989532278781388328483020531319767104282173642822265625)
def q11EdgeS005G005082F02LogP4 : Rat := ((243034351587183416430821843483278103371542796684664050249796210758261365886117944481 : Rat) / 496271257624277195908265754785171173470187414416574900697736879156534426211496207238940582275390625)
def q11EdgeS005G005082F02LogP5 : Rat := ((170641468103060722649530292409016550328483346521478034126425254852829162512049948634726726503890283884649 : Rat) / 2342334438877289375049801443727809236067964710318354942450887142297162992601159917260384633732951223451902141666412353515625)
def q11EdgeS005G005082F02LogP6 : Rat := ((119812324661940813038473279008647801961724395031171772210188362897021874653173553562913020543611668655955934705996190414891121 : Rat) / 11055507525895026472795414267885260447719589050200268357963535538083218048620092011343463215926111472950342686674881528245953587536871433258056640625)
theorem q11EdgeS005G005082F02LogH6_exact : hsum (q11EdgeS005G005082F02LogY ^ 2) 6 0 = q11EdgeS005G005082F02LogH6 := by
  have hBridge1 : q11EdgeS005G005082F02LogY = N3.frac (-26497717027) (2172525538525) := by simp only [q11EdgeS005G005082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2172525538525 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2172525538525 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4719867215543341259175625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-26497717027 : Int) * (-26497717027 : Int) * (4719867215543341259175625 : Int) = (702129007642965718729 : Int) * 2172525538525 * 2172525538525 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogY) = N3.frac (702129007642965718729) (4719867215543341259175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F02LogY ^ 2) = (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogY) := pow_two q11EdgeS005G005082F02LogY
  have hBridge8 : (q11EdgeS005G005082F02LogY ^ 2) = N3.frac (702129007642965718729) (4719867215543341259175625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G005082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G005082F02LogH5_exact : hsum (q11EdgeS005G005082F02LogY ^ 2) 5 1 = q11EdgeS005G005082F02LogH5 := by
  have hBridge1 : q11EdgeS005G005082F02LogY = N3.frac (-26497717027) (2172525538525) := by simp only [q11EdgeS005G005082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2172525538525 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2172525538525 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4719867215543341259175625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-26497717027 : Int) * (-26497717027 : Int) * (4719867215543341259175625 : Int) = (702129007642965718729 : Int) * 2172525538525 * 2172525538525 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogY) = N3.frac (702129007642965718729) (4719867215543341259175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F02LogY ^ 2) = (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogY) := pow_two q11EdgeS005G005082F02LogY
  have hBridge8 : (q11EdgeS005G005082F02LogY ^ 2) = N3.frac (702129007642965718729) (4719867215543341259175625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4719867215543341259175625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (702129007642965718729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4719867215543341259175625 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082F02LogY ^ 2) * q11EdgeS005G005082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G005082F02LogY ^ 2) * q11EdgeS005G005082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G005082F02LogY ^ 2) * q11EdgeS005G005082F02LogH6)) = q11EdgeS005G005082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082F02LogY ^ 2) 5 0 q11EdgeS005G005082F02LogH6 q11EdgeS005G005082F02LogH5 q11EdgeS005G005082F02LogH6_exact hBridge32
theorem q11EdgeS005G005082F02LogH4_exact : hsum (q11EdgeS005G005082F02LogY ^ 2) 4 2 = q11EdgeS005G005082F02LogH4 := by
  have hBridge1 : q11EdgeS005G005082F02LogY = N3.frac (-26497717027) (2172525538525) := by simp only [q11EdgeS005G005082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2172525538525 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2172525538525 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4719867215543341259175625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-26497717027 : Int) * (-26497717027 : Int) * (4719867215543341259175625 : Int) = (702129007642965718729 : Int) * 2172525538525 * 2172525538525 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogY) = N3.frac (702129007642965718729) (4719867215543341259175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F02LogY ^ 2) = (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogY) := pow_two q11EdgeS005G005082F02LogY
  have hBridge8 : (q11EdgeS005G005082F02LogY ^ 2) = N3.frac (702129007642965718729) (4719867215543341259175625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F02LogH4 = N3.frac (51924858532045540542400436) (467266854338790784658386875) := by simp only [q11EdgeS005G005082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4719867215543341259175625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (51918539370976753850931875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (702129007642965718729 : Int) * (1 : Int) * (51918539370976753850931875 : Int) = (702129007642965718729 : Int) * 4719867215543341259175625 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082F02LogY ^ 2) * q11EdgeS005G005082F02LogH5) = N3.frac (702129007642965718729) (51918539370976753850931875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (51918539370976753850931875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (467266854338790784658386875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 51918539370976753850931875 + (702129007642965718729 : Int) * 9) * (467266854338790784658386875 : Int) = (51924858532045540542400436 : Int) * 9 * 51918539370976753850931875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G005082F02LogY ^ 2) * q11EdgeS005G005082F02LogH5)) = N3.frac (51924858532045540542400436) (467266854338790784658386875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (467266854338790784658386875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (467266854338790784658386875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (51924858532045540542400436 : Int) * 467266854338790784658386875 = (51924858532045540542400436 : Int) * 467266854338790784658386875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G005082F02LogY ^ 2) * q11EdgeS005G005082F02LogH5)) = q11EdgeS005G005082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082F02LogY ^ 2) 4 1 q11EdgeS005G005082F02LogH5 q11EdgeS005G005082F02LogH4 q11EdgeS005G005082F02LogH5_exact hBridge32
theorem q11EdgeS005G005082F02LogH3_exact : hsum (q11EdgeS005G005082F02LogY ^ 2) 3 3 = q11EdgeS005G005082F02LogH3 := by
  have hBridge1 : q11EdgeS005G005082F02LogY = N3.frac (-26497717027) (2172525538525) := by simp only [q11EdgeS005G005082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2172525538525 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2172525538525 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4719867215543341259175625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-26497717027 : Int) * (-26497717027 : Int) * (4719867215543341259175625 : Int) = (702129007642965718729 : Int) * 2172525538525 * 2172525538525 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogY) = N3.frac (702129007642965718729) (4719867215543341259175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F02LogY ^ 2) = (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogY) := pow_two q11EdgeS005G005082F02LogY
  have hBridge8 : (q11EdgeS005G005082F02LogY ^ 2) = N3.frac (702129007642965718729) (4719867215543341259175625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F02LogH3 = N3.frac (2205692712349476233880037530044588222125026460682783) (15438062546926071417825019874061573462890433739453125) := by simp only [q11EdgeS005G005082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082F02LogH4 = N3.frac (51924858532045540542400436) (467266854338790784658386875) := by simp only [q11EdgeS005G005082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4719867215543341259175625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (467266854338790784658386875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2205437506703724488260717124865939066127204819921875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (702129007642965718729 : Int) * (51924858532045540542400436 : Int) * (2205437506703724488260717124865939066127204819921875 : Int) = (36457949393106517045772168378450856831662965844 : Int) * 4719867215543341259175625 * 467266854338790784658386875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082F02LogY ^ 2) * q11EdgeS005G005082F02LogH4) = N3.frac (36457949393106517045772168378450856831662965844) (2205437506703724488260717124865939066127204819921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2205437506703724488260717124865939066127204819921875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (15438062546926071417825019874061573462890433739453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2205437506703724488260717124865939066127204819921875 + (36457949393106517045772168378450856831662965844 : Int) * 7) * (15438062546926071417825019874061573462890433739453125 : Int) = (2205692712349476233880037530044588222125026460682783 : Int) * 7 * 2205437506703724488260717124865939066127204819921875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G005082F02LogY ^ 2) * q11EdgeS005G005082F02LogH4)) = N3.frac (2205692712349476233880037530044588222125026460682783) (15438062546926071417825019874061573462890433739453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15438062546926071417825019874061573462890433739453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15438062546926071417825019874061573462890433739453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2205692712349476233880037530044588222125026460682783 : Int) * 15438062546926071417825019874061573462890433739453125 = (2205692712349476233880037530044588222125026460682783 : Int) * 15438062546926071417825019874061573462890433739453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G005082F02LogY ^ 2) * q11EdgeS005G005082F02LogH4)) = q11EdgeS005G005082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082F02LogY ^ 2) 3 2 q11EdgeS005G005082F02LogH4 q11EdgeS005G005082F02LogH3 q11EdgeS005G005082F02LogH4_exact hBridge32
theorem q11EdgeS005G005082F02LogH2_exact : hsum (q11EdgeS005G005082F02LogY ^ 2) 2 4 = q11EdgeS005G005082F02LogH2 := by
  have hBridge1 : q11EdgeS005G005082F02LogY = N3.frac (-26497717027) (2172525538525) := by simp only [q11EdgeS005G005082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2172525538525 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2172525538525 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4719867215543341259175625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-26497717027 : Int) * (-26497717027 : Int) * (4719867215543341259175625 : Int) = (702129007642965718729 : Int) * 2172525538525 * 2172525538525 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogY) = N3.frac (702129007642965718729) (4719867215543341259175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F02LogY ^ 2) = (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogY) := pow_two q11EdgeS005G005082F02LogY
  have hBridge8 : (q11EdgeS005G005082F02LogY ^ 2) = N3.frac (702129007642965718729) (4719867215543341259175625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F02LogH2 = N3.frac (14574669738184067230629104562788136744152741798497263113561286796526836958432) (72865605286743899857219745869195502111638733228204598603267546334475830078125) := by simp only [q11EdgeS005G005082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082F02LogH3 = N3.frac (2205692712349476233880037530044588222125026460682783) (15438062546926071417825019874061573462890433739453125) := by simp only [q11EdgeS005G005082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4719867215543341259175625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15438062546926071417825019874061573462890433739453125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (72865605286743899857219745869195502111638733228204598603267546334475830078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (702129007642965718729 : Int) * (2205692712349476233880037530044588222125026460682783 : Int) * (72865605286743899857219745869195502111638733228204598603267546334475830078125 : Int) = (1548680835287259185155388949036321824995152856343392907777529631670942807 : Int) * 4719867215543341259175625 * 15438062546926071417825019874061573462890433739453125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082F02LogY ^ 2) * q11EdgeS005G005082F02LogH3) = N3.frac (1548680835287259185155388949036321824995152856343392907777529631670942807) (72865605286743899857219745869195502111638733228204598603267546334475830078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (72865605286743899857219745869195502111638733228204598603267546334475830078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (72865605286743899857219745869195502111638733228204598603267546334475830078125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 72865605286743899857219745869195502111638733228204598603267546334475830078125 + (1548680835287259185155388949036321824995152856343392907777529631670942807 : Int) * 5) * (72865605286743899857219745869195502111638733228204598603267546334475830078125 : Int) = (14574669738184067230629104562788136744152741798497263113561286796526836958432 : Int) * 5 * 72865605286743899857219745869195502111638733228204598603267546334475830078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G005082F02LogY ^ 2) * q11EdgeS005G005082F02LogH3)) = N3.frac (14574669738184067230629104562788136744152741798497263113561286796526836958432) (72865605286743899857219745869195502111638733228204598603267546334475830078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72865605286743899857219745869195502111638733228204598603267546334475830078125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (72865605286743899857219745869195502111638733228204598603267546334475830078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (14574669738184067230629104562788136744152741798497263113561286796526836958432 : Int) * 72865605286743899857219745869195502111638733228204598603267546334475830078125 = (14574669738184067230629104562788136744152741798497263113561286796526836958432 : Int) * 72865605286743899857219745869195502111638733228204598603267546334475830078125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G005082F02LogY ^ 2) * q11EdgeS005G005082F02LogH3)) = q11EdgeS005G005082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082F02LogY ^ 2) 2 3 q11EdgeS005G005082F02LogH3 q11EdgeS005G005082F02LogH2 q11EdgeS005G005082F02LogH3_exact hBridge32
theorem q11EdgeS005G005082F02LogH1_exact : hsum (q11EdgeS005G005082F02LogY ^ 2) 1 5 = q11EdgeS005G005082F02LogH1 := by
  have hBridge1 : q11EdgeS005G005082F02LogY = N3.frac (-26497717027) (2172525538525) := by simp only [q11EdgeS005G005082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2172525538525 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2172525538525 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4719867215543341259175625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-26497717027 : Int) * (-26497717027 : Int) * (4719867215543341259175625 : Int) = (702129007642965718729 : Int) * 2172525538525 * 2172525538525 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogY) = N3.frac (702129007642965718729) (4719867215543341259175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F02LogY ^ 2) = (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogY) := pow_two q11EdgeS005G005082F02LogY
  have hBridge8 : (q11EdgeS005G005082F02LogY ^ 2) = N3.frac (702129007642965718729) (4719867215543341259175625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F02LogH1 = N3.frac (114648893809608027396920701533588748574034883675533967240237988352561490407050017608338213736792107303) (343915981533624096764428168066123623214839878190686406183531657255478357364566871616585823516845703125) := by simp only [q11EdgeS005G005082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082F02LogH2 = N3.frac (14574669738184067230629104562788136744152741798497263113561286796526836958432) (72865605286743899857219745869195502111638733228204598603267546334475830078125) := by simp only [q11EdgeS005G005082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4719867215543341259175625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (72865605286743899857219745869195502111638733228204598603267546334475830078125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (343915981533624096764428168066123623214839878190686406183531657255478357364566871616585823516845703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (702129007642965718729 : Int) * (14574669738184067230629104562788136744152741798497263113561286796526836958432 : Int) * (343915981533624096764428168066123623214839878190686406183531657255478357364566871616585823516845703125 : Int) = (10233298399995142111312178214207502421590945305165179060769267402037952194393736142939231176872928 : Int) * 4719867215543341259175625 * 72865605286743899857219745869195502111638733228204598603267546334475830078125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082F02LogY ^ 2) * q11EdgeS005G005082F02LogH2) = N3.frac (10233298399995142111312178214207502421590945305165179060769267402037952194393736142939231176872928) (343915981533624096764428168066123623214839878190686406183531657255478357364566871616585823516845703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (343915981533624096764428168066123623214839878190686406183531657255478357364566871616585823516845703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (343915981533624096764428168066123623214839878190686406183531657255478357364566871616585823516845703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 343915981533624096764428168066123623214839878190686406183531657255478357364566871616585823516845703125 + (10233298399995142111312178214207502421590945305165179060769267402037952194393736142939231176872928 : Int) * 3) * (343915981533624096764428168066123623214839878190686406183531657255478357364566871616585823516845703125 : Int) = (114648893809608027396920701533588748574034883675533967240237988352561490407050017608338213736792107303 : Int) * 3 * 343915981533624096764428168066123623214839878190686406183531657255478357364566871616585823516845703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G005082F02LogY ^ 2) * q11EdgeS005G005082F02LogH2)) = N3.frac (114648893809608027396920701533588748574034883675533967240237988352561490407050017608338213736792107303) (343915981533624096764428168066123623214839878190686406183531657255478357364566871616585823516845703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (343915981533624096764428168066123623214839878190686406183531657255478357364566871616585823516845703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (343915981533624096764428168066123623214839878190686406183531657255478357364566871616585823516845703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (114648893809608027396920701533588748574034883675533967240237988352561490407050017608338213736792107303 : Int) * 343915981533624096764428168066123623214839878190686406183531657255478357364566871616585823516845703125 = (114648893809608027396920701533588748574034883675533967240237988352561490407050017608338213736792107303 : Int) * 343915981533624096764428168066123623214839878190686406183531657255478357364566871616585823516845703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G005082F02LogY ^ 2) * q11EdgeS005G005082F02LogH2)) = q11EdgeS005G005082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082F02LogY ^ 2) 1 4 q11EdgeS005G005082F02LogH2 q11EdgeS005G005082F02LogH1 q11EdgeS005G005082F02LogH2_exact hBridge32
theorem q11EdgeS005G005082F02LogH0_exact : hsum (q11EdgeS005G005082F02LogY ^ 2) 0 6 = q11EdgeS005G005082F02LogH0 := by
  have hBridge1 : q11EdgeS005G005082F02LogY = N3.frac (-26497717027) (2172525538525) := by simp only [q11EdgeS005G005082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2172525538525 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2172525538525 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4719867215543341259175625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-26497717027 : Int) * (-26497717027 : Int) * (4719867215543341259175625 : Int) = (702129007642965718729 : Int) * 2172525538525 * 2172525538525 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogY) = N3.frac (702129007642965718729) (4719867215543341259175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F02LogY ^ 2) = (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogY) := pow_two q11EdgeS005G005082F02LogY
  have hBridge8 : (q11EdgeS005G005082F02LogY ^ 2) = N3.frac (702129007642965718729) (4719867215543341259175625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F02LogH0 = N3.frac (1623318264455999440749257608654618351682105166811740050305927906047619087796559878545436962555206562739052869571047688871106012) (1623237766141961536909512400503371800595099544250619975118464789611933953872603822661446551176935197852168184174823760986328125) := by simp only [q11EdgeS005G005082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082F02LogH1 = N3.frac (114648893809608027396920701533588748574034883675533967240237988352561490407050017608338213736792107303) (343915981533624096764428168066123623214839878190686406183531657255478357364566871616585823516845703125) := by simp only [q11EdgeS005G005082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4719867215543341259175625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (343915981533624096764428168066123623214839878190686406183531657255478357364566871616585823516845703125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1623237766141961536909512400503371800595099544250619975118464789611933953872603822661446551176935197852168184174823760986328125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (702129007642965718729 : Int) * (114648893809608027396920701533588748574034883675533967240237988352561490407050017608338213736792107303 : Int) * (1623237766141961536909512400503371800595099544250619975118464789611933953872603822661446551176935197852168184174823760986328125 : Int) = (80498314037903839745208151246551087005622561120075187463116435685133923956055883990411378271364886884685396223927884777887 : Int) * 4719867215543341259175625 * 343915981533624096764428168066123623214839878190686406183531657255478357364566871616585823516845703125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082F02LogY ^ 2) * q11EdgeS005G005082F02LogH1) = N3.frac (80498314037903839745208151246551087005622561120075187463116435685133923956055883990411378271364886884685396223927884777887) (1623237766141961536909512400503371800595099544250619975118464789611933953872603822661446551176935197852168184174823760986328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1623237766141961536909512400503371800595099544250619975118464789611933953872603822661446551176935197852168184174823760986328125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1623237766141961536909512400503371800595099544250619975118464789611933953872603822661446551176935197852168184174823760986328125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1623237766141961536909512400503371800595099544250619975118464789611933953872603822661446551176935197852168184174823760986328125 + (80498314037903839745208151246551087005622561120075187463116435685133923956055883990411378271364886884685396223927884777887 : Int) * 1) * (1623237766141961536909512400503371800595099544250619975118464789611933953872603822661446551176935197852168184174823760986328125 : Int) = (1623318264455999440749257608654618351682105166811740050305927906047619087796559878545436962555206562739052869571047688871106012 : Int) * 1 * 1623237766141961536909512400503371800595099544250619975118464789611933953872603822661446551176935197852168184174823760986328125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G005082F02LogY ^ 2) * q11EdgeS005G005082F02LogH1)) = N3.frac (1623318264455999440749257608654618351682105166811740050305927906047619087796559878545436962555206562739052869571047688871106012) (1623237766141961536909512400503371800595099544250619975118464789611933953872603822661446551176935197852168184174823760986328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1623237766141961536909512400503371800595099544250619975118464789611933953872603822661446551176935197852168184174823760986328125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1623237766141961536909512400503371800595099544250619975118464789611933953872603822661446551176935197852168184174823760986328125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1623318264455999440749257608654618351682105166811740050305927906047619087796559878545436962555206562739052869571047688871106012 : Int) * 1623237766141961536909512400503371800595099544250619975118464789611933953872603822661446551176935197852168184174823760986328125 = (1623318264455999440749257608654618351682105166811740050305927906047619087796559878545436962555206562739052869571047688871106012 : Int) * 1623237766141961536909512400503371800595099544250619975118464789611933953872603822661446551176935197852168184174823760986328125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G005082F02LogY ^ 2) * q11EdgeS005G005082F02LogH1)) = q11EdgeS005G005082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082F02LogY ^ 2) 0 5 q11EdgeS005G005082F02LogH1 q11EdgeS005G005082F02LogH0 q11EdgeS005G005082F02LogH1_exact hBridge32
theorem q11EdgeS005G005082F02LogP0_exact : (q11EdgeS005G005082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G005082F02LogP0 := by
  have hBridge1 : q11EdgeS005G005082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G005082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G005082F02LogP1_exact : (q11EdgeS005G005082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G005082F02LogP1 := by
  have hBridge1 : q11EdgeS005G005082F02LogP1 = N3.frac (702129007642965718729) (4719867215543341259175625) := by simp only [q11EdgeS005G005082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F02LogY = N3.frac (-26497717027) (2172525538525) := by simp only [q11EdgeS005G005082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2172525538525 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2172525538525 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4719867215543341259175625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-26497717027 : Int) * (-26497717027 : Int) * (4719867215543341259175625 : Int) = (702129007642965718729 : Int) * 2172525538525 * 2172525538525 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogY) = N3.frac (702129007642965718729) (4719867215543341259175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F02LogY ^ 2) = (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogY) := pow_two q11EdgeS005G005082F02LogY
  have hBridge10 : (q11EdgeS005G005082F02LogY ^ 2) = N3.frac (702129007642965718729) (4719867215543341259175625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4719867215543341259175625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4719867215543341259175625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (702129007642965718729 : Int) * (4719867215543341259175625 : Int) = (702129007642965718729 : Int) * 1 * 4719867215543341259175625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F02LogP0 * (q11EdgeS005G005082F02LogY ^ 2)) = N3.frac (702129007642965718729) (4719867215543341259175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4719867215543341259175625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4719867215543341259175625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (702129007642965718729 : Int) * 4719867215543341259175625 = (702129007642965718729 : Int) * 4719867215543341259175625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082F02LogP0 * (q11EdgeS005G005082F02LogY ^ 2)) = q11EdgeS005G005082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F02LogY ^ 2) 0 q11EdgeS005G005082F02LogP0 q11EdgeS005G005082F02LogP1 q11EdgeS005G005082F02LogP0_exact hBridge19
theorem q11EdgeS005G005082F02LogP2_exact : (q11EdgeS005G005082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G005082F02LogP2 := by
  have hBridge1 : q11EdgeS005G005082F02LogP2 = N3.frac (492985143373695812665873059666699541375441) (22277146532360853416774920453191303698254594140625) := by simp only [q11EdgeS005G005082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082F02LogP1 = N3.frac (702129007642965718729) (4719867215543341259175625) := by simp only [q11EdgeS005G005082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F02LogY = N3.frac (-26497717027) (2172525538525) := by simp only [q11EdgeS005G005082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2172525538525 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2172525538525 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4719867215543341259175625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-26497717027 : Int) * (-26497717027 : Int) * (4719867215543341259175625 : Int) = (702129007642965718729 : Int) * 2172525538525 * 2172525538525 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogY) = N3.frac (702129007642965718729) (4719867215543341259175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F02LogY ^ 2) = (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogY) := pow_two q11EdgeS005G005082F02LogY
  have hBridge10 : (q11EdgeS005G005082F02LogY ^ 2) = N3.frac (702129007642965718729) (4719867215543341259175625) := hBridge9.trans hBridge8
  have hInt11 : (4719867215543341259175625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4719867215543341259175625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (22277146532360853416774920453191303698254594140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (702129007642965718729 : Int) * (702129007642965718729 : Int) * (22277146532360853416774920453191303698254594140625 : Int) = (492985143373695812665873059666699541375441 : Int) * 4719867215543341259175625 * 4719867215543341259175625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F02LogP1 * (q11EdgeS005G005082F02LogY ^ 2)) = N3.frac (492985143373695812665873059666699541375441) (22277146532360853416774920453191303698254594140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22277146532360853416774920453191303698254594140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (22277146532360853416774920453191303698254594140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (492985143373695812665873059666699541375441 : Int) * 22277146532360853416774920453191303698254594140625 = (492985143373695812665873059666699541375441 : Int) * 22277146532360853416774920453191303698254594140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082F02LogP1 * (q11EdgeS005G005082F02LogY ^ 2)) = q11EdgeS005G005082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F02LogY ^ 2) 1 q11EdgeS005G005082F02LogP1 q11EdgeS005G005082F02LogP2 q11EdgeS005G005082F02LogP1_exact hBridge19
theorem q11EdgeS005G005082F02LogP3_exact : (q11EdgeS005G005082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G005082F02LogP3 := by
  have hBridge1 : q11EdgeS005G005082F02LogP3 = N3.frac (346139169499698217899134914195562313292171575324842095794334489) (105145173573945021438989532278781388328483020531319767104282173642822265625) := by simp only [q11EdgeS005G005082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082F02LogP2 = N3.frac (492985143373695812665873059666699541375441) (22277146532360853416774920453191303698254594140625) := by simp only [q11EdgeS005G005082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F02LogY = N3.frac (-26497717027) (2172525538525) := by simp only [q11EdgeS005G005082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2172525538525 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2172525538525 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4719867215543341259175625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-26497717027 : Int) * (-26497717027 : Int) * (4719867215543341259175625 : Int) = (702129007642965718729 : Int) * 2172525538525 * 2172525538525 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogY) = N3.frac (702129007642965718729) (4719867215543341259175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F02LogY ^ 2) = (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogY) := pow_two q11EdgeS005G005082F02LogY
  have hBridge10 : (q11EdgeS005G005082F02LogY ^ 2) = N3.frac (702129007642965718729) (4719867215543341259175625) := hBridge9.trans hBridge8
  have hInt11 : (22277146532360853416774920453191303698254594140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4719867215543341259175625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (105145173573945021438989532278781388328483020531319767104282173642822265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (492985143373695812665873059666699541375441 : Int) * (702129007642965718729 : Int) * (105145173573945021438989532278781388328483020531319767104282173642822265625 : Int) = (346139169499698217899134914195562313292171575324842095794334489 : Int) * 22277146532360853416774920453191303698254594140625 * 4719867215543341259175625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F02LogP2 * (q11EdgeS005G005082F02LogY ^ 2)) = N3.frac (346139169499698217899134914195562313292171575324842095794334489) (105145173573945021438989532278781388328483020531319767104282173642822265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (105145173573945021438989532278781388328483020531319767104282173642822265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (105145173573945021438989532278781388328483020531319767104282173642822265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (346139169499698217899134914195562313292171575324842095794334489 : Int) * 105145173573945021438989532278781388328483020531319767104282173642822265625 = (346139169499698217899134914195562313292171575324842095794334489 : Int) * 105145173573945021438989532278781388328483020531319767104282173642822265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082F02LogP2 * (q11EdgeS005G005082F02LogY ^ 2)) = q11EdgeS005G005082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F02LogY ^ 2) 2 q11EdgeS005G005082F02LogP2 q11EdgeS005G005082F02LogP3 q11EdgeS005G005082F02LogP2_exact hBridge19
theorem q11EdgeS005G005082F02LogP4_exact : (q11EdgeS005G005082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G005082F02LogP4 := by
  have hBridge1 : q11EdgeS005G005082F02LogP4 = N3.frac (243034351587183416430821843483278103371542796684664050249796210758261365886117944481) (496271257624277195908265754785171173470187414416574900697736879156534426211496207238940582275390625) := by simp only [q11EdgeS005G005082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082F02LogP3 = N3.frac (346139169499698217899134914195562313292171575324842095794334489) (105145173573945021438989532278781388328483020531319767104282173642822265625) := by simp only [q11EdgeS005G005082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F02LogY = N3.frac (-26497717027) (2172525538525) := by simp only [q11EdgeS005G005082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2172525538525 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2172525538525 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4719867215543341259175625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-26497717027 : Int) * (-26497717027 : Int) * (4719867215543341259175625 : Int) = (702129007642965718729 : Int) * 2172525538525 * 2172525538525 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogY) = N3.frac (702129007642965718729) (4719867215543341259175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F02LogY ^ 2) = (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogY) := pow_two q11EdgeS005G005082F02LogY
  have hBridge10 : (q11EdgeS005G005082F02LogY ^ 2) = N3.frac (702129007642965718729) (4719867215543341259175625) := hBridge9.trans hBridge8
  have hInt11 : (105145173573945021438989532278781388328483020531319767104282173642822265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4719867215543341259175625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (496271257624277195908265754785171173470187414416574900697736879156534426211496207238940582275390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (346139169499698217899134914195562313292171575324842095794334489 : Int) * (702129007642965718729 : Int) * (496271257624277195908265754785171173470187414416574900697736879156534426211496207238940582275390625 : Int) = (243034351587183416430821843483278103371542796684664050249796210758261365886117944481 : Int) * 105145173573945021438989532278781388328483020531319767104282173642822265625 * 4719867215543341259175625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F02LogP3 * (q11EdgeS005G005082F02LogY ^ 2)) = N3.frac (243034351587183416430821843483278103371542796684664050249796210758261365886117944481) (496271257624277195908265754785171173470187414416574900697736879156534426211496207238940582275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (496271257624277195908265754785171173470187414416574900697736879156534426211496207238940582275390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (496271257624277195908265754785171173470187414416574900697736879156534426211496207238940582275390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (243034351587183416430821843483278103371542796684664050249796210758261365886117944481 : Int) * 496271257624277195908265754785171173470187414416574900697736879156534426211496207238940582275390625 = (243034351587183416430821843483278103371542796684664050249796210758261365886117944481 : Int) * 496271257624277195908265754785171173470187414416574900697736879156534426211496207238940582275390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082F02LogP3 * (q11EdgeS005G005082F02LogY ^ 2)) = q11EdgeS005G005082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F02LogY ^ 2) 3 q11EdgeS005G005082F02LogP3 q11EdgeS005G005082F02LogP4 q11EdgeS005G005082F02LogP3_exact hBridge19
theorem q11EdgeS005G005082F02LogP5_exact : (q11EdgeS005G005082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G005082F02LogP5 := by
  have hBridge1 : q11EdgeS005G005082F02LogP5 = N3.frac (170641468103060722649530292409016550328483346521478034126425254852829162512049948634726726503890283884649) (2342334438877289375049801443727809236067964710318354942450887142297162992601159917260384633732951223451902141666412353515625) := by simp only [q11EdgeS005G005082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082F02LogP4 = N3.frac (243034351587183416430821843483278103371542796684664050249796210758261365886117944481) (496271257624277195908265754785171173470187414416574900697736879156534426211496207238940582275390625) := by simp only [q11EdgeS005G005082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F02LogY = N3.frac (-26497717027) (2172525538525) := by simp only [q11EdgeS005G005082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2172525538525 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2172525538525 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4719867215543341259175625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-26497717027 : Int) * (-26497717027 : Int) * (4719867215543341259175625 : Int) = (702129007642965718729 : Int) * 2172525538525 * 2172525538525 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogY) = N3.frac (702129007642965718729) (4719867215543341259175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F02LogY ^ 2) = (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogY) := pow_two q11EdgeS005G005082F02LogY
  have hBridge10 : (q11EdgeS005G005082F02LogY ^ 2) = N3.frac (702129007642965718729) (4719867215543341259175625) := hBridge9.trans hBridge8
  have hInt11 : (496271257624277195908265754785171173470187414416574900697736879156534426211496207238940582275390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4719867215543341259175625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2342334438877289375049801443727809236067964710318354942450887142297162992601159917260384633732951223451902141666412353515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (243034351587183416430821843483278103371542796684664050249796210758261365886117944481 : Int) * (702129007642965718729 : Int) * (2342334438877289375049801443727809236067964710318354942450887142297162992601159917260384633732951223451902141666412353515625 : Int) = (170641468103060722649530292409016550328483346521478034126425254852829162512049948634726726503890283884649 : Int) * 496271257624277195908265754785171173470187414416574900697736879156534426211496207238940582275390625 * 4719867215543341259175625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F02LogP4 * (q11EdgeS005G005082F02LogY ^ 2)) = N3.frac (170641468103060722649530292409016550328483346521478034126425254852829162512049948634726726503890283884649) (2342334438877289375049801443727809236067964710318354942450887142297162992601159917260384633732951223451902141666412353515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2342334438877289375049801443727809236067964710318354942450887142297162992601159917260384633732951223451902141666412353515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2342334438877289375049801443727809236067964710318354942450887142297162992601159917260384633732951223451902141666412353515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (170641468103060722649530292409016550328483346521478034126425254852829162512049948634726726503890283884649 : Int) * 2342334438877289375049801443727809236067964710318354942450887142297162992601159917260384633732951223451902141666412353515625 = (170641468103060722649530292409016550328483346521478034126425254852829162512049948634726726503890283884649 : Int) * 2342334438877289375049801443727809236067964710318354942450887142297162992601159917260384633732951223451902141666412353515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082F02LogP4 * (q11EdgeS005G005082F02LogY ^ 2)) = q11EdgeS005G005082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F02LogY ^ 2) 4 q11EdgeS005G005082F02LogP4 q11EdgeS005G005082F02LogP5 q11EdgeS005G005082F02LogP4_exact hBridge19
theorem q11EdgeS005G005082F02LogP6_exact : (q11EdgeS005G005082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G005082F02LogP6 := by
  have hBridge1 : q11EdgeS005G005082F02LogP6 = N3.frac (119812324661940813038473279008647801961724395031171772210188362897021874653173553562913020543611668655955934705996190414891121) (11055507525895026472795414267885260447719589050200268357963535538083218048620092011343463215926111472950342686674881528245953587536871433258056640625) := by simp only [q11EdgeS005G005082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082F02LogP5 = N3.frac (170641468103060722649530292409016550328483346521478034126425254852829162512049948634726726503890283884649) (2342334438877289375049801443727809236067964710318354942450887142297162992601159917260384633732951223451902141666412353515625) := by simp only [q11EdgeS005G005082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F02LogY = N3.frac (-26497717027) (2172525538525) := by simp only [q11EdgeS005G005082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2172525538525 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2172525538525 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4719867215543341259175625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-26497717027 : Int) * (-26497717027 : Int) * (4719867215543341259175625 : Int) = (702129007642965718729 : Int) * 2172525538525 * 2172525538525 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogY) = N3.frac (702129007642965718729) (4719867215543341259175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F02LogY ^ 2) = (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogY) := pow_two q11EdgeS005G005082F02LogY
  have hBridge10 : (q11EdgeS005G005082F02LogY ^ 2) = N3.frac (702129007642965718729) (4719867215543341259175625) := hBridge9.trans hBridge8
  have hInt11 : (2342334438877289375049801443727809236067964710318354942450887142297162992601159917260384633732951223451902141666412353515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4719867215543341259175625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11055507525895026472795414267885260447719589050200268357963535538083218048620092011343463215926111472950342686674881528245953587536871433258056640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (170641468103060722649530292409016550328483346521478034126425254852829162512049948634726726503890283884649 : Int) * (702129007642965718729 : Int) * (11055507525895026472795414267885260447719589050200268357963535538083218048620092011343463215926111472950342686674881528245953587536871433258056640625 : Int) = (119812324661940813038473279008647801961724395031171772210188362897021874653173553562913020543611668655955934705996190414891121 : Int) * 2342334438877289375049801443727809236067964710318354942450887142297162992601159917260384633732951223451902141666412353515625 * 4719867215543341259175625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F02LogP5 * (q11EdgeS005G005082F02LogY ^ 2)) = N3.frac (119812324661940813038473279008647801961724395031171772210188362897021874653173553562913020543611668655955934705996190414891121) (11055507525895026472795414267885260447719589050200268357963535538083218048620092011343463215926111472950342686674881528245953587536871433258056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11055507525895026472795414267885260447719589050200268357963535538083218048620092011343463215926111472950342686674881528245953587536871433258056640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11055507525895026472795414267885260447719589050200268357963535538083218048620092011343463215926111472950342686674881528245953587536871433258056640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (119812324661940813038473279008647801961724395031171772210188362897021874653173553562913020543611668655955934705996190414891121 : Int) * 11055507525895026472795414267885260447719589050200268357963535538083218048620092011343463215926111472950342686674881528245953587536871433258056640625 = (119812324661940813038473279008647801961724395031171772210188362897021874653173553562913020543611668655955934705996190414891121 : Int) * 11055507525895026472795414267885260447719589050200268357963535538083218048620092011343463215926111472950342686674881528245953587536871433258056640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082F02LogP5 * (q11EdgeS005G005082F02LogY ^ 2)) = q11EdgeS005G005082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F02LogY ^ 2) 5 q11EdgeS005G005082F02LogP5 q11EdgeS005G005082F02LogP6 q11EdgeS005G005082F02LogP5_exact hBridge19
def q11EdgeS005G005082F02LogPositive : QI := ⟨((3021671306417 : Rat) / 1099511627776), ((3021671306419 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G005082F02LogPositive_exact : logPos q11EdgeS005G005082F02LogArgument q11EdgeS005G005082F02LogK = q11EdgeS005G005082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G005082F02LogArgument q11EdgeS005G005082F02LogK q11EdgeS005G005082F02LogDown q11EdgeS005G005082F02LogUp q11EdgeS005G005082F02LogY q11EdgeS005G005082F02LogH0 q11EdgeS005G005082F02LogP6 q11EdgeS005G005082F02LogPositive
    q11EdgeS005G005082F02LogDown_exact q11EdgeS005G005082F02LogUp_exact q11EdgeS005G005082F02LogY_exact q11EdgeS005G005082F02LogH0_exact q11EdgeS005G005082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082F02LogDown = N3.frac (1073013910749) (1099511627776) := by simp only [q11EdgeS005G005082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082F02LogUp = N3.frac (536506955375) (549755813888) := by simp only [q11EdgeS005G005082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G005082F02LogY = N3.frac (-26497717027) (2172525538525) := by simp only [q11EdgeS005G005082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G005082F02LogH0 = N3.frac (1623318264455999440749257608654618351682105166811740050305927906047619087796559878545436962555206562739052869571047688871106012) (1623237766141961536909512400503371800595099544250619975118464789611933953872603822661446551176935197852168184174823760986328125) := by simp only [q11EdgeS005G005082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G005082F02LogP6 = N3.frac (119812324661940813038473279008647801961724395031171772210188362897021874653173553562913020543611668655955934705996190414891121) (11055507525895026472795414267885260447719589050200268357963535538083218048620092011343463215926111472950342686674881528245953587536871433258056640625) := by simp only [q11EdgeS005G005082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1073013910749 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G005082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2172525538525 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-26497717027 : Int) * 1 < (0 : Int) * 2172525538525 := by decide +kernel
  have hBridge16 : q11EdgeS005G005082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G005082F02LogY) = N3.frac (26497717027) (2172525538525) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-26497717027) (2172525538525))
  have hInt18 : (2172525538525 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1623237766141961536909512400503371800595099544250619975118464789611933953872603822661446551176935197852168184174823760986328125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3526525502041682999574175092098753302166167552849060229009364817722917638903811129071532767351175113272809107663280374083788394927978515625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-26497717027 : Int) * (1623318264455999440749257608654618351682105166811740050305927906047619087796559878545436962555206562739052869571047688871106012 : Int) * (3526525502041682999574175092098753302166167552849060229009364817722917638903811129071532767351175113272809107663280374083788394927978515625 : Int) = (-43014228016315825273444080974456783259553592169832119634489222435112452575517112605758476995854258364992744979885960531628904182494466324 : Int) * 2172525538525 * 1623237766141961536909512400503371800595099544250619975118464789611933953872603822661446551176935197852168184174823760986328125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogH0) = N3.frac (-43014228016315825273444080974456783259553592169832119634489222435112452575517112605758476995854258364992744979885960531628904182494466324) (3526525502041682999574175092098753302166167552849060229009364817722917638903811129071532767351175113272809107663280374083788394927978515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3526525502041682999574175092098753302166167552849060229009364817722917638903811129071532767351175113272809107663280374083788394927978515625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3526525502041682999574175092098753302166167552849060229009364817722917638903811129071532767351175113272809107663280374083788394927978515625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-43014228016315825273444080974456783259553592169832119634489222435112452575517112605758476995854258364992744979885960531628904182494466324 : Int) * (3526525502041682999574175092098753302166167552849060229009364817722917638903811129071532767351175113272809107663280374083788394927978515625 : Int) = (-86028456032631650546888161948913566519107184339664239268978444870224905151034225211516953991708516729985489959771921063257808364988932648 : Int) * 1 * 3526525502041682999574175092098753302166167552849060229009364817722917638903811129071532767351175113272809107663280374083788394927978515625 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogH0)) = N3.frac (-86028456032631650546888161948913566519107184339664239268978444870224905151034225211516953991708516729985489959771921063257808364988932648) (3526525502041682999574175092098753302166167552849060229009364817722917638903811129071532767351175113272809107663280374083788394927978515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2172525538525 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (11055507525895026472795414267885260447719589050200268357963535538083218048620092011343463215926111472950342686674881528245953587536871433258056640625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (24018372441362282770428988644487894067091882809478031273484247517187218937343365030079007831918403684380624215951642333743115316415697338832648098468780517578125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (26497717027 : Int) * (119812324661940813038473279008647801961724395031171772210188362897021874653173553562913020543611668655955934705996190414891121 : Int) * (24018372441362282770428988644487894067091882809478031273484247517187218937343365030079007831918403684380624215951642333743115316415697338832648098468780517578125 : Int) = (3174753075239161100515777011271968542287308504498754464255673606413671575588856589830096860178459708620805776020775493753794651272817267 : Int) * 2172525538525 * 11055507525895026472795414267885260447719589050200268357963535538083218048620092011343463215926111472950342686674881528245953587536871433258056640625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G005082F02LogY) * q11EdgeS005G005082F02LogP6) = N3.frac (3174753075239161100515777011271968542287308504498754464255673606413671575588856589830096860178459708620805776020775493753794651272817267) (24018372441362282770428988644487894067091882809478031273484247517187218937343365030079007831918403684380624215951642333743115316415697338832648098468780517578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2172525538525 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2172525538525 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4719867215543341259175625 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-26497717027 : Int) * (-26497717027 : Int) * (4719867215543341259175625 : Int) = (702129007642965718729 : Int) * 2172525538525 * 2172525538525 := by decide +kernel
  have hBridge37 : (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogY) = N3.frac (702129007642965718729) (4719867215543341259175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G005082F02LogY ^ 2) = (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogY) := pow_two q11EdgeS005G005082F02LogY
  have hBridge39 : (q11EdgeS005G005082F02LogY ^ 2) = N3.frac (702129007642965718729) (4719867215543341259175625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4719867215543341259175625 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4719867215543341259175625 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4719867215543341259175625 - (702129007642965718729 : Int) * 1) * (4719867215543341259175625 : Int) = (4719165086535698293456896 : Int) * 1 * 4719867215543341259175625 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G005082F02LogY ^ 2)) = N3.frac (4719165086535698293456896) (4719867215543341259175625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (24018372441362282770428988644487894067091882809478031273484247517187218937343365030079007831918403684380624215951642333743115316415697338832648098468780517578125 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4719867215543341259175625 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (24014799460336054576545675260293092593367457893375795107953681033760139942035074554908094116553022746927840705661436901081095724658159779840000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4719165086535698293456896 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (3174753075239161100515777011271968542287308504498754464255673606413671575588856589830096860178459708620805776020775493753794651272817267 : Int) * 4719867215543341259175625 * (24014799460336054576545675260293092593367457893375795107953681033760139942035074554908094116553022746927840705661436901081095724658159779840000000000000000000000 : Int) = (3174753075239161100515777011271968542287308504498754464255673606413671575588856589830096860178459708620805776020775493753794651272817267 : Int) * 24018372441362282770428988644487894067091882809478031273484247517187218937343365030079007831918403684380624215951642333743115316415697338832648098468780517578125 * (4719165086535698293456896 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G005082F02LogY) * q11EdgeS005G005082F02LogP6) / ((1 : Rat) - (q11EdgeS005G005082F02LogY ^ 2))) = N3.frac (3174753075239161100515777011271968542287308504498754464255673606413671575588856589830096860178459708620805776020775493753794651272817267) (24014799460336054576545675260293092593367457893375795107953681033760139942035074554908094116553022746927840705661436901081095724658159779840000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (24014799460336054576545675260293092593367457893375795107953681033760139942035074554908094116553022746927840705661436901081095724658159779840000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (12007399730168027288272837630146546296683728946687897553976840516880069971017537277454047058276511373463920352830718450540547862329079889920000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (3174753075239161100515777011271968542287308504498754464255673606413671575588856589830096860178459708620805776020775493753794651272817267 : Int) * (12007399730168027288272837630146546296683728946687897553976840516880069971017537277454047058276511373463920352830718450540547862329079889920000000000000000000000 : Int) = (3174753075239161100515777011271968542287308504498754464255673606413671575588856589830096860178459708620805776020775493753794651272817267 : Int) * 1 * 24014799460336054576545675260293092593367457893375795107953681033760139942035074554908094116553022746927840705661436901081095724658159779840000000000000000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G005082F02LogY) * q11EdgeS005G005082F02LogP6) / ((1 : Rat) - (q11EdgeS005G005082F02LogY ^ 2)))) = N3.frac (3174753075239161100515777011271968542287308504498754464255673606413671575588856589830096860178459708620805776020775493753794651272817267) (12007399730168027288272837630146546296683728946687897553976840516880069971017537277454047058276511373463920352830718450540547862329079889920000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS005G005082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G005082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G005082F02LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G005082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((536506955375 : Int) * 1099511627776 - (1073013910749 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G005082F02LogUp - q11EdgeS005G005082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1073013910749 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1073013910749 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1073013910749 : Int) = (1 : Int) * 1099511627776 * (1073013910749 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G005082F02LogUp - q11EdgeS005G005082F02LogDown) / q11EdgeS005G005082F02LogDown) = N3.frac (1) (1073013910749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3526525502041682999574175092098753302166167552849060229009364817722917638903811129071532767351175113272809107663280374083788394927978515625 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (12007399730168027288272837630146546296683728946687897553976840516880069971017537277454047058276511373463920352830718450540547862329079889920000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (1867817735803915355953552520245018312817468947262561841729730747070233106602728020937296209065235102538832054884778425639640778584523538432000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-86028456032631650546888161948913566519107184339664239268978444870224905151034225211516953991708516729985489959771921063257808364988932648 : Int) * 12007399730168027288272837630146546296683728946687897553976840516880069971017537277454047058276511373463920352830718450540547862329079889920000000000000000000000 - (3174753075239161100515777011271968542287308504498754464255673606413671575588856589830096860178459708620805776020775493753794651272817267 : Int) * 3526525502041682999574175092098753302166167552849060229009364817722917638903811129071532767351175113272809107663280374083788394927978515625) * (1867817735803915355953552520245018312817468947262561841729730747070233106602728020937296209065235102538832054884778425639640778584523538432000000000000000000000 : Int) = (-45564813261253272620072301343099290196656122954555056037308789157499322296961054381121490866197201049650612434996433793054130448183836714909697225762313957337 : Int) * 3526525502041682999574175092098753302166167552849060229009364817722917638903811129071532767351175113272809107663280374083788394927978515625 * 12007399730168027288272837630146546296683728946687897553976840516880069971017537277454047058276511373463920352830718450540547862329079889920000000000000000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082F02LogY) * q11EdgeS005G005082F02LogP6) / ((1 : Rat) - (q11EdgeS005G005082F02LogY ^ 2))))) = N3.frac (-45564813261253272620072301343099290196656122954555056037308789157499322296961054381121490866197201049650612434996433793054130448183836714909697225762313957337) (1867817735803915355953552520245018312817468947262561841729730747070233106602728020937296209065235102538832054884778425639640778584523538432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G005082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1867817735803915355953552520245018312817468947262561841729730747070233106602728020937296209065235102538832054884778425639640778584523538432000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1867817735803915355953552520245018312817468947262561841729730747070233106602728020937296209065235102538832054884778425639640778584523538432000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-45564813261253272620072301343099290196656122954555056037308789157499322296961054381121490866197201049650612434996433793054130448183836714909697225762313957337 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 1867817735803915355953552520245018312817468947262561841729730747070233106602728020937296209065235102538832054884778425639640778584523538432000000000000000000000) * (1867817735803915355953552520245018312817468947262561841729730747070233106602728020937296209065235102538832054884778425639640778584523538432000000000000000000000 : Int) = (5133125576228125695168667233133768756230317442469534571515865751236407899465681150125476555206956908959215264228785277755793404420382820137107269873541410099239 : Int) * 1867817735803915355953552520245018312817468947262561841729730747070233106602728020937296209065235102538832054884778425639640778584523538432000000000000000000000 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082F02LogY) * q11EdgeS005G005082F02LogP6) / ((1 : Rat) - (q11EdgeS005G005082F02LogY ^ 2))))) + ((q11EdgeS005G005082F02LogK : Rat) * L2.lo)) = N3.frac (5133125576228125695168667233133768756230317442469534571515865751236407899465681150125476555206956908959215264228785277755793404420382820137107269873541410099239) (1867817735803915355953552520245018312817468947262561841729730747070233106602728020937296209065235102538832054884778425639640778584523538432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3526525502041682999574175092098753302166167552849060229009364817722917638903811129071532767351175113272809107663280374083788394927978515625 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (12007399730168027288272837630146546296683728946687897553976840516880069971017537277454047058276511373463920352830718450540547862329079889920000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (84051798111176191017909863411025824076786102626815282877837883618160489797122760942178329407935579614247442469815029153783835036303559229440000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-86028456032631650546888161948913566519107184339664239268978444870224905151034225211516953991708516729985489959771921063257808364988932648 : Int) * 12007399730168027288272837630146546296683728946687897553976840516880069971017537277454047058276511373463920352830718450540547862329079889920000000000000000000000 + (3174753075239161100515777011271968542287308504498754464255673606413671575588856589830096860178459708620805776020775493753794651272817267 : Int) * 3526525502041682999574175092098753302166167552849060229009364817722917638903811129071532767351175113272809107663280374083788394927978515625) * (84051798111176191017909863411025824076786102626815282877837883618160489797122760942178329407935579614247442469815029153783835036303559229440000000000000000000000 : Int) = (-2050416596756397267903209113896414710594118312076819714119303489768406520800747867719977297576815803242019938218797022251515178887408361314023822034186308638427 : Int) * 3526525502041682999574175092098753302166167552849060229009364817722917638903811129071532767351175113272809107663280374083788394927978515625 * 12007399730168027288272837630146546296683728946687897553976840516880069971017537277454047058276511373463920352830718450540547862329079889920000000000000000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082F02LogY) * q11EdgeS005G005082F02LogP6) / ((1 : Rat) - (q11EdgeS005G005082F02LogY ^ 2))))) = N3.frac (-2050416596756397267903209113896414710594118312076819714119303489768406520800747867719977297576815803242019938218797022251515178887408361314023822034186308638427) (84051798111176191017909863411025824076786102626815282877837883618160489797122760942178329407935579614247442469815029153783835036303559229440000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (84051798111176191017909863411025824076786102626815282877837883618160489797122760942178329407935579614247442469815029153783835036303559229440000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1073013910749 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (84051798111176191017909863411025824076786102626815282877837883618160489797122760942178329407935579614247442469815029153783835036303559229440000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-2050416596756397267903209113896414710594118312076819714119303489768406520800747867719977297576815803242019938218797022251515178887408361314023822034186308638427 : Int) * 1073013910749 + (1 : Int) * 84051798111176191017909863411025824076786102626815282877837883618160489797122760942178329407935579614247442469815029153783835036303559229440000000000000000000000) * (84051798111176191017909863411025824076786102626815282877837883618160489797122760942178329407935579614247442469815029153783835036303559229440000000000000000000000 : Int) = (-2050416596678064827597281306093093749576624676533284803556300970196084297635447853439348773156300542058714636064837274277232927578060070754023822034186308638427 : Int) * 84051798111176191017909863411025824076786102626815282877837883618160489797122760942178329407935579614247442469815029153783835036303559229440000000000000000000000 * 1073013910749 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082F02LogY) * q11EdgeS005G005082F02LogP6) / ((1 : Rat) - (q11EdgeS005G005082F02LogY ^ 2))))) + ((q11EdgeS005G005082F02LogUp - q11EdgeS005G005082F02LogDown) / q11EdgeS005G005082F02LogDown)) = N3.frac (-2050416596678064827597281306093093749576624676533284803556300970196084297635447853439348773156300542058714636064837274277232927578060070754023822034186308638427) (84051798111176191017909863411025824076786102626815282877837883618160489797122760942178329407935579614247442469815029153783835036303559229440000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G005082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (84051798111176191017909863411025824076786102626815282877837883618160489797122760942178329407935579614247442469815029153783835036303559229440000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (84051798111176191017909863411025824076786102626815282877837883618160489797122760942178329407935579614247442469815029153783835036303559229440000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-2050416596678064827597281306093093749576624676533284803556300970196084297635447853439348773156300542058714636064837274277232927578060070754023822034186308638427 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 84051798111176191017909863411025824076786102626815282877837883618160489797122760942178329407935579614247442469815029153783835036303559229440000000000000000000000) * (84051798111176191017909863411025824076786102626815282877837883618160489797122760942178329407935579614247442469815029153783835036303559229440000000000000000000000 : Int) = (230990650930343988723232204937810673103708825221194851732643697758037001813194802883830205259324125452108963131437082063877895911386699604201875037579695510825253 : Int) * 84051798111176191017909863411025824076786102626815282877837883618160489797122760942178329407935579614247442469815029153783835036303559229440000000000000000000000 * 125000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082F02LogY) * q11EdgeS005G005082F02LogP6) / ((1 : Rat) - (q11EdgeS005G005082F02LogY ^ 2))))) + ((q11EdgeS005G005082F02LogUp - q11EdgeS005G005082F02LogDown) / q11EdgeS005G005082F02LogDown)) + ((q11EdgeS005G005082F02LogK : Rat) * L2.hi)) = N3.frac (230990650930343988723232204937810673103708825221194851732643697758037001813194802883830205259324125452108963131437082063877895911386699604201875037579695510825253) (84051798111176191017909863411025824076786102626815282877837883618160489797122760942178329407935579614247442469815029153783835036303559229440000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1867817735803915355953552520245018312817468947262561841729730747070233106602728020937296209065235102538832054884778425639640778584523538432000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (3021671306417 : Int) * 1867817735803915355953552520245018312817468947262561841729730747070233106602728020937296209065235102538832054884778425639640778584523538432000000000000000000000 ≤ (5133125576228125695168667233133768756230317442469534571515865751236407899465681150125476555206956908959215264228785277755793404420382820137107269873541410099239 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (5133125576228125695168667233133768756230317442469534571515865751236407899465681150125476555206956908959215264228785277755793404420382820137107269873541410099239 : Int) * 1099511627776 < ((3021671306417 : Int)+1) * 1867817735803915355953552520245018312817468947262561841729730747070233106602728020937296209065235102538832054884778425639640778584523538432000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082F02LogY) * q11EdgeS005G005082F02LogP6) / ((1 : Rat) - (q11EdgeS005G005082F02LogY ^ 2))))) + ((q11EdgeS005G005082F02LogK : Rat) * L2.lo))) = N3.frac (3021671306417) 1099511627776 := root129_rdn_cert (3021671306417 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (84051798111176191017909863411025824076786102626815282877837883618160489797122760942178329407935579614247442469815029153783835036303559229440000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((3021671306419 : Int)-1) * 84051798111176191017909863411025824076786102626815282877837883618160489797122760942178329407935579614247442469815029153783835036303559229440000000000000000000000 < (230990650930343988723232204937810673103708825221194851732643697758037001813194802883830205259324125452108963131437082063877895911386699604201875037579695510825253 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (230990650930343988723232204937810673103708825221194851732643697758037001813194802883830205259324125452108963131437082063877895911386699604201875037579695510825253 : Int) * 1099511627776 ≤ (3021671306419 : Int) * 84051798111176191017909863411025824076786102626815282877837883618160489797122760942178329407935579614247442469815029153783835036303559229440000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082F02LogY) * q11EdgeS005G005082F02LogP6) / ((1 : Rat) - (q11EdgeS005G005082F02LogY ^ 2))))) + ((q11EdgeS005G005082F02LogUp - q11EdgeS005G005082F02LogDown) / q11EdgeS005G005082F02LogDown)) + ((q11EdgeS005G005082F02LogK : Rat) * L2.hi))) = N3.frac (3021671306419) 1099511627776 := root129_rup_cert (3021671306419 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G005082F02LogPositive.lo = N3.frac (3021671306417) (1099511627776) := by simp only [q11EdgeS005G005082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G005082F02LogPositive.hi = N3.frac (3021671306419) (1099511627776) := by simp only [q11EdgeS005G005082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (3021671306417 : Int) * 1099511627776 = (3021671306417 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082F02LogY) * q11EdgeS005G005082F02LogP6) / ((1 : Rat) - (q11EdgeS005G005082F02LogY ^ 2))))) + ((q11EdgeS005G005082F02LogK : Rat) * L2.lo))) = q11EdgeS005G005082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (3021671306419 : Int) * 1099511627776 = (3021671306419 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G005082F02LogY * q11EdgeS005G005082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082F02LogY) * q11EdgeS005G005082F02LogP6) / ((1 : Rat) - (q11EdgeS005G005082F02LogY ^ 2))))) + ((q11EdgeS005G005082F02LogUp - q11EdgeS005G005082F02LogDown) / q11EdgeS005G005082F02LogDown)) + ((q11EdgeS005G005082F02LogK : Rat) * L2.hi))) = q11EdgeS005G005082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G005082F02LogValue : QI := ⟨((3021671306417 : Rat) / 1099511627776), ((3021671306419 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G005082F02LogValue_exact : logI q11EdgeS005G005082F02LogArgument = q11EdgeS005G005082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G005082F02LogArgument q11EdgeS005G005082F02LogK q11EdgeS005G005082F02LogPositive q11EdgeS005G005082F02LogValue q11EdgeS005G005082F02LogK_exact q11EdgeS005G005082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082F02LogArgument = N3.frac (1983087667072018472017671256733004143356201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (127003709306597597437112105862930025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 127003709306597597437112105862930025000000 < (1983087667072018472017671256733004143356201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G005082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082F02LogPositive.lo = N3.frac (3021671306417) (1099511627776) := by simp only [q11EdgeS005G005082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G005082F02LogPositive.hi = N3.frac (3021671306419) (1099511627776) := by simp only [q11EdgeS005G005082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G005082F02LogValue.lo = N3.frac (3021671306417) (1099511627776) := by simp only [q11EdgeS005G005082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G005082F02LogValue.hi = N3.frac (3021671306419) (1099511627776) := by simp only [q11EdgeS005G005082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3021671306417 : Int) * 1099511627776 = (3021671306417 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G005082F02LogPositive.lo = q11EdgeS005G005082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3021671306419 : Int) * 1099511627776 = (3021671306419 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G005082F02LogPositive.hi = q11EdgeS005G005082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G005082F02AtanMagnitude : Rat := ((1348731849832019873101 : Rat) / 404981560470000000000)
def q11EdgeS005G005082F02AtanReduced : Rat := ((404981560470000000000 : Rat) / 1348731849832019873101)
def q11EdgeS005G005082F02AtanRatio : Rat := ((271194392047980126899 : Rat) / 5799908959798079492404)
def q11EdgeS005G005082F02AtanDown : Rat := ((51411391025 : Rat) / 1099511627776)
def q11EdgeS005G005082F02AtanUp : Rat := ((25705695513 : Rat) / 549755813888)
def q11EdgeS005G005082F02AtanIndex : Nat := 1
theorem q11EdgeS005G005082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G005082F02AtanArgument = q11EdgeS005G005082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G005082F02AtanArgument = N3.frac (1348731849832019873101) (404981560470000000000) := by simp only [q11EdgeS005G005082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 404981560470000000000 ≤ (1348731849832019873101 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G005082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G005082F02AtanMagnitude = N3.frac (1348731849832019873101) (404981560470000000000) := by simp only [q11EdgeS005G005082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1348731849832019873101 : Int) * 404981560470000000000 = (1348731849832019873101 : Int) * 404981560470000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G005082F02AtanArgument = q11EdgeS005G005082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G005082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G005082F02AtanMagnitude = q11EdgeS005G005082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G005082F02AtanMagnitude = N3.frac (1348731849832019873101) (404981560470000000000) := by simp only [q11EdgeS005G005082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 404981560470000000000 < (1348731849832019873101 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G005082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1348731849832019873101 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1348731849832019873101 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 404981560470000000000 * (1348731849832019873101 : Int) = (404981560470000000000 : Int) * 1 * (1348731849832019873101 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G005082F02AtanMagnitude) = N3.frac (404981560470000000000) (1348731849832019873101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G005082F02AtanReduced = N3.frac (404981560470000000000) (1348731849832019873101) := by simp only [q11EdgeS005G005082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (1348731849832019873101 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1348731849832019873101 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (404981560470000000000 : Int) * 1348731849832019873101 = (404981560470000000000 : Int) * 1348731849832019873101 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G005082F02AtanMagnitude) = q11EdgeS005G005082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G005082F02AtanIndex_exact : atIdx q11EdgeS005G005082F02AtanReduced = q11EdgeS005G005082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G005082F02AtanReduced = N3.frac (404981560470000000000) (1348731849832019873101) := by simp only [q11EdgeS005G005082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (1348731849832019873101 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 1348731849832019873101 ≤ (404981560470000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G005082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1348731849832019873101 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (404981560470000000000 : Int) * 8 < (3 : Int) * 1348731849832019873101 := by decide +kernel
  have hBridge25 : q11EdgeS005G005082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G005082F02AtanIndex]
theorem q11EdgeS005G005082F02AtanRatio_exact : (q11EdgeS005G005082F02AtanReduced - (q11EdgeS005G005082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G005082F02AtanReduced * ((q11EdgeS005G005082F02AtanIndex : Rat) / 4)) = q11EdgeS005G005082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G005082F02AtanReduced = N3.frac (404981560470000000000) (1348731849832019873101) := by simp only [q11EdgeS005G005082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G005082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G005082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G005082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G005082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1348731849832019873101 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5394927399328079492404 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((404981560470000000000 : Int) * 4 - (1 : Int) * 1348731849832019873101) * (5394927399328079492404 : Int) = (271194392047980126899 : Int) * 1348731849832019873101 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G005082F02AtanReduced - ((q11EdgeS005G005082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (271194392047980126899) (5394927399328079492404) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1348731849832019873101 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1348731849832019873101 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (404981560470000000000 : Int) * (1 : Int) * (1348731849832019873101 : Int) = (101245390117500000000 : Int) * 1348731849832019873101 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082F02AtanReduced * ((q11EdgeS005G005082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (101245390117500000000) (1348731849832019873101) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1348731849832019873101 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1348731849832019873101 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1348731849832019873101 + (101245390117500000000 : Int) * 1) * (1348731849832019873101 : Int) = (1449977239949519873101 : Int) * 1 * 1348731849832019873101 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G005082F02AtanReduced * ((q11EdgeS005G005082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1449977239949519873101) (1348731849832019873101) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5394927399328079492404 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1348731849832019873101 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5799908959798079492404 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1449977239949519873101 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (271194392047980126899 : Int) * 1348731849832019873101 * (5799908959798079492404 : Int) = (271194392047980126899 : Int) * 5394927399328079492404 * (1449977239949519873101 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G005082F02AtanReduced - ((q11EdgeS005G005082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G005082F02AtanReduced * ((q11EdgeS005G005082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (271194392047980126899) (5799908959798079492404) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G005082F02AtanRatio = N3.frac (271194392047980126899) (5799908959798079492404) := by simp only [q11EdgeS005G005082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (5799908959798079492404 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (5799908959798079492404 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (271194392047980126899 : Int) * 5799908959798079492404 = (271194392047980126899 : Int) * 5799908959798079492404 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G005082F02AtanReduced - ((q11EdgeS005G005082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G005082F02AtanReduced * ((q11EdgeS005G005082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G005082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G005082F02AtanDown_exact : rdn q11EdgeS005G005082F02AtanRatio = q11EdgeS005G005082F02AtanDown := by
  have hBridge1 : q11EdgeS005G005082F02AtanRatio = N3.frac (271194392047980126899) (5799908959798079492404) := by simp only [q11EdgeS005G005082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (5799908959798079492404 : Nat) := by decide +kernel
  have hInt3 : (51411391025 : Int) * 5799908959798079492404 ≤ (271194392047980126899 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (271194392047980126899 : Int) * 1099511627776 < ((51411391025 : Int)+1) * 5799908959798079492404 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G005082F02AtanRatio) = N3.frac (51411391025) 1099511627776 := root129_rdn_cert (51411391025 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G005082F02AtanDown = N3.frac (51411391025) (1099511627776) := by simp only [q11EdgeS005G005082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (51411391025 : Int) * 1099511627776 = (51411391025 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G005082F02AtanRatio) = q11EdgeS005G005082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G005082F02AtanUp_exact : rup q11EdgeS005G005082F02AtanRatio = q11EdgeS005G005082F02AtanUp := by
  have hBridge1 : q11EdgeS005G005082F02AtanRatio = N3.frac (271194392047980126899) (5799908959798079492404) := by simp only [q11EdgeS005G005082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (5799908959798079492404 : Nat) := by decide +kernel
  have hInt3 : ((51411391026 : Int)-1) * 5799908959798079492404 < (271194392047980126899 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (271194392047980126899 : Int) * 1099511627776 ≤ (51411391026 : Int) * 5799908959798079492404 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G005082F02AtanRatio) = N3.frac (51411391026) 1099511627776 := root129_rup_cert (51411391026 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G005082F02AtanUp = N3.frac (25705695513) (549755813888) := by simp only [q11EdgeS005G005082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (51411391026 : Int) * 549755813888 = (25705695513 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G005082F02AtanRatio) = q11EdgeS005G005082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G005082F02AtanH0 : Rat := ((1788196718375657615402730867281409736725014978447669083487342062110119312900912086321220912490861351365776842947414799340193 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G005082F02AtanH1 : Rat := ((492766751223016174085750966022789330503371350585584420744124697669498953012996414687516912311882431 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G005082F02AtanH2 : Rat := ((1222516106147354761499550797605474096865420380275330923822884377719088257893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G005082F02AtanH3 : Rat := ((144443060313971066515507887701932374084387970543999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G005082F02AtanH4 : Rat := ((13274395835616791866812311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G005082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G005082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G005082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G005082F02AtanP1 : Rat := ((2643131127125450550625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G005082F02AtanP2 : Rat := ((6986142155179454639528191449402115687890625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G005082F02AtanP3 : Rat := ((18465289788878096208733314194146000021856640149070204551025390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G005082F02AtanP4 : Rat := ((48806182212375435269268659158805533039748709764028555298585608970979000537261962890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G005082F02AtanP5 : Rat := ((129001139401686000002824198591946338949714346472525805078063098225875861912497072732041518058872222900390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G005082F02AtanP6 : Rat := ((340966926987245686856780618960910987260116494831690154664003628472435404239804350734261089980673072384551082925856113433837890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G005082F02AtanH6_exact : hsum (-q11EdgeS005G005082F02AtanDown ^ 2) 6 0 = q11EdgeS005G005082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G005082F02AtanDown = N3.frac (51411391025) (1099511627776) := by simp only [q11EdgeS005G005082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51411391025 : Int) * (51411391025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2643131127125450550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanDown) = N3.frac (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F02AtanDown ^ 2) = (q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanDown) := pow_two q11EdgeS005G005082F02AtanDown
  have hBridge8 : (q11EdgeS005G005082F02AtanDown ^ 2) = N3.frac (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F02AtanDown ^ 2)) = N3.frac (-2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G005082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G005082F02AtanH5_exact : hsum (-q11EdgeS005G005082F02AtanDown ^ 2) 5 1 = q11EdgeS005G005082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G005082F02AtanDown = N3.frac (51411391025) (1099511627776) := by simp only [q11EdgeS005G005082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51411391025 : Int) * (51411391025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2643131127125450550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanDown) = N3.frac (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F02AtanDown ^ 2) = (q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanDown) := pow_two q11EdgeS005G005082F02AtanDown
  have hBridge8 : (q11EdgeS005G005082F02AtanDown ^ 2) = N3.frac (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F02AtanDown ^ 2)) = N3.frac (-2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2643131127125450550625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G005082F02AtanDown ^ 2)) * q11EdgeS005G005082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G005082F02AtanDown ^ 2)) * q11EdgeS005G005082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G005082F02AtanDown ^ 2)) * q11EdgeS005G005082F02AtanH6)) = q11EdgeS005G005082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082F02AtanDown ^ 2) 5 0 q11EdgeS005G005082F02AtanH6 q11EdgeS005G005082F02AtanH5 q11EdgeS005G005082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6d5bc6151a110255 : q11EdgeS005G005082F02AtanH4 = N3.frac (13274395835616791866812311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G005082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F02AtanH4_exact : hsum (-q11EdgeS005G005082F02AtanDown ^ 2) 4 2 = q11EdgeS005G005082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G005082F02AtanDown = N3.frac (51411391025) (1099511627776) := by simp only [q11EdgeS005G005082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51411391025 : Int) * (51411391025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2643131127125450550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanDown) = N3.frac (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F02AtanDown ^ 2) = (q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanDown) := pow_two q11EdgeS005G005082F02AtanDown
  have hBridge8 : (q11EdgeS005G005082F02AtanDown ^ 2) = N3.frac (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F02AtanDown ^ 2)) = N3.frac (-2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F02AtanH4 = N3.frac (13274395835616791866812311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6d5bc6151a110255
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2643131127125450550625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2643131127125450550625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G005082F02AtanDown ^ 2)) * q11EdgeS005G005082F02AtanH5) = N3.frac (-2643131127125450550625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2643131127125450550625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13274395835616791866812311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G005082F02AtanDown ^ 2)) * q11EdgeS005G005082F02AtanH5)) = N3.frac (13274395835616791866812311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13274395835616791866812311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13274395835616791866812311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G005082F02AtanDown ^ 2)) * q11EdgeS005G005082F02AtanH5)) = q11EdgeS005G005082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082F02AtanDown ^ 2) 4 1 q11EdgeS005G005082F02AtanH5 q11EdgeS005G005082F02AtanH4 q11EdgeS005G005082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_207105634bfb6bf0 : q11EdgeS005G005082F02AtanH3 = N3.frac (144443060313971066515507887701932374084387970543999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G005082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F02AtanH3_exact : hsum (-q11EdgeS005G005082F02AtanDown ^ 2) 3 3 = q11EdgeS005G005082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G005082F02AtanDown = N3.frac (51411391025) (1099511627776) := by simp only [q11EdgeS005G005082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51411391025 : Int) * (51411391025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2643131127125450550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanDown) = N3.frac (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F02AtanDown ^ 2) = (q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanDown) := pow_two q11EdgeS005G005082F02AtanDown
  have hBridge8 : (q11EdgeS005G005082F02AtanDown ^ 2) = N3.frac (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F02AtanDown ^ 2)) = N3.frac (-2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F02AtanH3 = N3.frac (144443060313971066515507887701932374084387970543999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_207105634bfb6bf0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082F02AtanH4 = N3.frac (13274395835616791866812311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6d5bc6151a110255
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2643131127125450550625 : Int) * (13274395835616791866812311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-35085968826903198093844390997092123078478744375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082F02AtanDown ^ 2)) * q11EdgeS005G005082F02AtanH4) = N3.frac (-35085968826903198093844390997092123078478744375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-35085968826903198093844390997092123078478744375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144443060313971066515507887701932374084387970543999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G005082F02AtanDown ^ 2)) * q11EdgeS005G005082F02AtanH4)) = N3.frac (144443060313971066515507887701932374084387970543999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144443060313971066515507887701932374084387970543999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144443060313971066515507887701932374084387970543999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G005082F02AtanDown ^ 2)) * q11EdgeS005G005082F02AtanH4)) = q11EdgeS005G005082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082F02AtanDown ^ 2) 3 2 q11EdgeS005G005082F02AtanH4 q11EdgeS005G005082F02AtanH3 q11EdgeS005G005082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c7f3f75987d5742c : q11EdgeS005G005082F02AtanH2 = N3.frac (1222516106147354761499550797605474096865420380275330923822884377719088257893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G005082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F02AtanH2_exact : hsum (-q11EdgeS005G005082F02AtanDown ^ 2) 2 4 = q11EdgeS005G005082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G005082F02AtanDown = N3.frac (51411391025) (1099511627776) := by simp only [q11EdgeS005G005082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51411391025 : Int) * (51411391025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2643131127125450550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanDown) = N3.frac (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F02AtanDown ^ 2) = (q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanDown) := pow_two q11EdgeS005G005082F02AtanDown
  have hBridge8 : (q11EdgeS005G005082F02AtanDown ^ 2) = N3.frac (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F02AtanDown ^ 2)) = N3.frac (-2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F02AtanH2 = N3.frac (1222516106147354761499550797605474096865420380275330923822884377719088257893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c7f3f75987d5742c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082F02AtanH3 = N3.frac (144443060313971066515507887701932374084387970543999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_207105634bfb6bf0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2643131127125450550625 : Int) * (144443060313971066515507887701932374084387970543999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-381781948813115780334874081873686920605192051894602831077743955339449375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082F02AtanDown ^ 2)) * q11EdgeS005G005082F02AtanH3) = N3.frac (-381781948813115780334874081873686920605192051894602831077743955339449375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-381781948813115780334874081873686920605192051894602831077743955339449375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222516106147354761499550797605474096865420380275330923822884377719088257893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G005082F02AtanDown ^ 2)) * q11EdgeS005G005082F02AtanH3)) = N3.frac (1222516106147354761499550797605474096865420380275330923822884377719088257893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222516106147354761499550797605474096865420380275330923822884377719088257893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222516106147354761499550797605474096865420380275330923822884377719088257893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G005082F02AtanDown ^ 2)) * q11EdgeS005G005082F02AtanH3)) = q11EdgeS005G005082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082F02AtanDown ^ 2) 2 3 q11EdgeS005G005082F02AtanH3 q11EdgeS005G005082F02AtanH2 q11EdgeS005G005082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fbb2d9cc8a5fc666 : q11EdgeS005G005082F02AtanH1 = N3.frac (492766751223016174085750966022789330503371350585584420744124697669498953012996414687516912311882431) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G005082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F02AtanH1_exact : hsum (-q11EdgeS005G005082F02AtanDown ^ 2) 1 5 = q11EdgeS005G005082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G005082F02AtanDown = N3.frac (51411391025) (1099511627776) := by simp only [q11EdgeS005G005082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51411391025 : Int) * (51411391025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2643131127125450550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanDown) = N3.frac (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F02AtanDown ^ 2) = (q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanDown) := pow_two q11EdgeS005G005082F02AtanDown
  have hBridge8 : (q11EdgeS005G005082F02AtanDown ^ 2) = N3.frac (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F02AtanDown ^ 2)) = N3.frac (-2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F02AtanH1 = N3.frac (492766751223016174085750966022789330503371350585584420744124697669498953012996414687516912311882431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fbb2d9cc8a5fc666
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082F02AtanH2 = N3.frac (1222516106147354761499550797605474096865420380275330923822884377719088257893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c7f3f75987d5742c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2643131127125450550625 : Int) * (1222516106147354761499550797605474096865420380275330923822884377719088257893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-646254074714054947499048102377207969853394078802369113641913737433803642331552367787329770466625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082F02AtanDown ^ 2)) * q11EdgeS005G005082F02AtanH2) = N3.frac (-646254074714054947499048102377207969853394078802369113641913737433803642331552367787329770466625) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-646254074714054947499048102377207969853394078802369113641913737433803642331552367787329770466625 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492766751223016174085750966022789330503371350585584420744124697669498953012996414687516912311882431 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G005082F02AtanDown ^ 2)) * q11EdgeS005G005082F02AtanH2)) = N3.frac (492766751223016174085750966022789330503371350585584420744124697669498953012996414687516912311882431) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492766751223016174085750966022789330503371350585584420744124697669498953012996414687516912311882431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492766751223016174085750966022789330503371350585584420744124697669498953012996414687516912311882431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G005082F02AtanDown ^ 2)) * q11EdgeS005G005082F02AtanH2)) = q11EdgeS005G005082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082F02AtanDown ^ 2) 1 4 q11EdgeS005G005082F02AtanH2 q11EdgeS005G005082F02AtanH1 q11EdgeS005G005082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e4675fc05eca5c8a : q11EdgeS005G005082F02AtanH0 = N3.frac (1788196718375657615402730867281409736725014978447669083487342062110119312900912086321220912490861351365776842947414799340193) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G005082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F02AtanH0_exact : hsum (-q11EdgeS005G005082F02AtanDown ^ 2) 0 6 = q11EdgeS005G005082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G005082F02AtanDown = N3.frac (51411391025) (1099511627776) := by simp only [q11EdgeS005G005082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51411391025 : Int) * (51411391025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2643131127125450550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanDown) = N3.frac (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F02AtanDown ^ 2) = (q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanDown) := pow_two q11EdgeS005G005082F02AtanDown
  have hBridge8 : (q11EdgeS005G005082F02AtanDown ^ 2) = N3.frac (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F02AtanDown ^ 2)) = N3.frac (-2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F02AtanH0 = N3.frac (1788196718375657615402730867281409736725014978447669083487342062110119312900912086321220912490861351365776842947414799340193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e4675fc05eca5c8a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082F02AtanH1 = N3.frac (492766751223016174085750966022789330503371350585584420744124697669498953012996414687516912311882431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fbb2d9cc8a5fc666
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2643131127125450550625 : Int) * (492766751223016174085750966022789330503371350585584420744124697669498953012996414687516912311882431 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-1302447138570037228821118916677492185471135982982810904304871972549489156758861557123317332274165819304055229699213569375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082F02AtanDown ^ 2)) * q11EdgeS005G005082F02AtanH1) = N3.frac (-1302447138570037228821118916677492185471135982982810904304871972549489156758861557123317332274165819304055229699213569375) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-1302447138570037228821118916677492185471135982982810904304871972549489156758861557123317332274165819304055229699213569375 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1788196718375657615402730867281409736725014978447669083487342062110119312900912086321220912490861351365776842947414799340193 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G005082F02AtanDown ^ 2)) * q11EdgeS005G005082F02AtanH1)) = N3.frac (1788196718375657615402730867281409736725014978447669083487342062110119312900912086321220912490861351365776842947414799340193) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1788196718375657615402730867281409736725014978447669083487342062110119312900912086321220912490861351365776842947414799340193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1788196718375657615402730867281409736725014978447669083487342062110119312900912086321220912490861351365776842947414799340193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G005082F02AtanDown ^ 2)) * q11EdgeS005G005082F02AtanH1)) = q11EdgeS005G005082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082F02AtanDown ^ 2) 0 5 q11EdgeS005G005082F02AtanH1 q11EdgeS005G005082F02AtanH0 q11EdgeS005G005082F02AtanH1_exact hBridge33
theorem q11EdgeS005G005082F02AtanP0_exact : (q11EdgeS005G005082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G005082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G005082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G005082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0bdf3b40300d0b55 : q11EdgeS005G005082F02AtanP1 = N3.frac (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G005082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F02AtanP1_exact : (q11EdgeS005G005082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G005082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G005082F02AtanP1 = N3.frac (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0bdf3b40300d0b55
  have hBridge2 : q11EdgeS005G005082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F02AtanDown = N3.frac (51411391025) (1099511627776) := by simp only [q11EdgeS005G005082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51411391025 : Int) * (51411391025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2643131127125450550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanDown) = N3.frac (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F02AtanDown ^ 2) = (q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanDown) := pow_two q11EdgeS005G005082F02AtanDown
  have hBridge10 : (q11EdgeS005G005082F02AtanDown ^ 2) = N3.frac (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2643131127125450550625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2643131127125450550625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082F02AtanP0 * (q11EdgeS005G005082F02AtanDown ^ 2)) = N3.frac (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2643131127125450550625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2643131127125450550625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082F02AtanP0 * (q11EdgeS005G005082F02AtanDown ^ 2)) = q11EdgeS005G005082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F02AtanDown ^ 2) 0 q11EdgeS005G005082F02AtanP0 q11EdgeS005G005082F02AtanP1 q11EdgeS005G005082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_635e9e63dc24399b : q11EdgeS005G005082F02AtanP2 = N3.frac (6986142155179454639528191449402115687890625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G005082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F02AtanP2_exact : (q11EdgeS005G005082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G005082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G005082F02AtanP2 = N3.frac (6986142155179454639528191449402115687890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_635e9e63dc24399b
  have hBridge2 : q11EdgeS005G005082F02AtanP1 = N3.frac (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0bdf3b40300d0b55
  have hBridge3 : q11EdgeS005G005082F02AtanDown = N3.frac (51411391025) (1099511627776) := by simp only [q11EdgeS005G005082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51411391025 : Int) * (51411391025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2643131127125450550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanDown) = N3.frac (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F02AtanDown ^ 2) = (q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanDown) := pow_two q11EdgeS005G005082F02AtanDown
  have hBridge10 : (q11EdgeS005G005082F02AtanDown ^ 2) = N3.frac (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2643131127125450550625 : Int) * (2643131127125450550625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (6986142155179454639528191449402115687890625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082F02AtanP1 * (q11EdgeS005G005082F02AtanDown ^ 2)) = N3.frac (6986142155179454639528191449402115687890625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6986142155179454639528191449402115687890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (6986142155179454639528191449402115687890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082F02AtanP1 * (q11EdgeS005G005082F02AtanDown ^ 2)) = q11EdgeS005G005082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F02AtanDown ^ 2) 1 q11EdgeS005G005082F02AtanP1 q11EdgeS005G005082F02AtanP2 q11EdgeS005G005082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_96554cdb72422bb9 : q11EdgeS005G005082F02AtanP3 = N3.frac (18465289788878096208733314194146000021856640149070204551025390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G005082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F02AtanP3_exact : (q11EdgeS005G005082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G005082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G005082F02AtanP3 = N3.frac (18465289788878096208733314194146000021856640149070204551025390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_96554cdb72422bb9
  have hBridge2 : q11EdgeS005G005082F02AtanP2 = N3.frac (6986142155179454639528191449402115687890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_635e9e63dc24399b
  have hBridge3 : q11EdgeS005G005082F02AtanDown = N3.frac (51411391025) (1099511627776) := by simp only [q11EdgeS005G005082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51411391025 : Int) * (51411391025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2643131127125450550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanDown) = N3.frac (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F02AtanDown ^ 2) = (q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanDown) := pow_two q11EdgeS005G005082F02AtanDown
  have hBridge10 : (q11EdgeS005G005082F02AtanDown ^ 2) = N3.frac (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6986142155179454639528191449402115687890625 : Int) * (2643131127125450550625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (18465289788878096208733314194146000021856640149070204551025390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082F02AtanP2 * (q11EdgeS005G005082F02AtanDown ^ 2)) = N3.frac (18465289788878096208733314194146000021856640149070204551025390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18465289788878096208733314194146000021856640149070204551025390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (18465289788878096208733314194146000021856640149070204551025390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082F02AtanP2 * (q11EdgeS005G005082F02AtanDown ^ 2)) = q11EdgeS005G005082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F02AtanDown ^ 2) 2 q11EdgeS005G005082F02AtanP2 q11EdgeS005G005082F02AtanP3 q11EdgeS005G005082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7cbc0212b82934c4 : q11EdgeS005G005082F02AtanP4 = N3.frac (48806182212375435269268659158805533039748709764028555298585608970979000537261962890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G005082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F02AtanP4_exact : (q11EdgeS005G005082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G005082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G005082F02AtanP4 = N3.frac (48806182212375435269268659158805533039748709764028555298585608970979000537261962890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7cbc0212b82934c4
  have hBridge2 : q11EdgeS005G005082F02AtanP3 = N3.frac (18465289788878096208733314194146000021856640149070204551025390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_96554cdb72422bb9
  have hBridge3 : q11EdgeS005G005082F02AtanDown = N3.frac (51411391025) (1099511627776) := by simp only [q11EdgeS005G005082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51411391025 : Int) * (51411391025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2643131127125450550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanDown) = N3.frac (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F02AtanDown ^ 2) = (q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanDown) := pow_two q11EdgeS005G005082F02AtanDown
  have hBridge10 : (q11EdgeS005G005082F02AtanDown ^ 2) = N3.frac (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18465289788878096208733314194146000021856640149070204551025390625 : Int) * (2643131127125450550625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (48806182212375435269268659158805533039748709764028555298585608970979000537261962890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082F02AtanP3 * (q11EdgeS005G005082F02AtanDown ^ 2)) = N3.frac (48806182212375435269268659158805533039748709764028555298585608970979000537261962890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48806182212375435269268659158805533039748709764028555298585608970979000537261962890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (48806182212375435269268659158805533039748709764028555298585608970979000537261962890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082F02AtanP3 * (q11EdgeS005G005082F02AtanDown ^ 2)) = q11EdgeS005G005082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F02AtanDown ^ 2) 3 q11EdgeS005G005082F02AtanP3 q11EdgeS005G005082F02AtanP4 q11EdgeS005G005082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e551056c7758efe2 : q11EdgeS005G005082F02AtanP5 = N3.frac (129001139401686000002824198591946338949714346472525805078063098225875861912497072732041518058872222900390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G005082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F02AtanP5_exact : (q11EdgeS005G005082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G005082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G005082F02AtanP5 = N3.frac (129001139401686000002824198591946338949714346472525805078063098225875861912497072732041518058872222900390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e551056c7758efe2
  have hBridge2 : q11EdgeS005G005082F02AtanP4 = N3.frac (48806182212375435269268659158805533039748709764028555298585608970979000537261962890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7cbc0212b82934c4
  have hBridge3 : q11EdgeS005G005082F02AtanDown = N3.frac (51411391025) (1099511627776) := by simp only [q11EdgeS005G005082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51411391025 : Int) * (51411391025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2643131127125450550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanDown) = N3.frac (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F02AtanDown ^ 2) = (q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanDown) := pow_two q11EdgeS005G005082F02AtanDown
  have hBridge10 : (q11EdgeS005G005082F02AtanDown ^ 2) = N3.frac (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48806182212375435269268659158805533039748709764028555298585608970979000537261962890625 : Int) * (2643131127125450550625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (129001139401686000002824198591946338949714346472525805078063098225875861912497072732041518058872222900390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082F02AtanP4 * (q11EdgeS005G005082F02AtanDown ^ 2)) = N3.frac (129001139401686000002824198591946338949714346472525805078063098225875861912497072732041518058872222900390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129001139401686000002824198591946338949714346472525805078063098225875861912497072732041518058872222900390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (129001139401686000002824198591946338949714346472525805078063098225875861912497072732041518058872222900390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082F02AtanP4 * (q11EdgeS005G005082F02AtanDown ^ 2)) = q11EdgeS005G005082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F02AtanDown ^ 2) 4 q11EdgeS005G005082F02AtanP4 q11EdgeS005G005082F02AtanP5 q11EdgeS005G005082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f971b339e6ef5395 : q11EdgeS005G005082F02AtanP6 = N3.frac (340966926987245686856780618960910987260116494831690154664003628472435404239804350734261089980673072384551082925856113433837890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G005082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F02AtanP6_exact : (q11EdgeS005G005082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G005082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G005082F02AtanP6 = N3.frac (340966926987245686856780618960910987260116494831690154664003628472435404239804350734261089980673072384551082925856113433837890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f971b339e6ef5395
  have hBridge2 : q11EdgeS005G005082F02AtanP5 = N3.frac (129001139401686000002824198591946338949714346472525805078063098225875861912497072732041518058872222900390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e551056c7758efe2
  have hBridge3 : q11EdgeS005G005082F02AtanDown = N3.frac (51411391025) (1099511627776) := by simp only [q11EdgeS005G005082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51411391025 : Int) * (51411391025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2643131127125450550625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanDown) = N3.frac (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F02AtanDown ^ 2) = (q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanDown) := pow_two q11EdgeS005G005082F02AtanDown
  have hBridge10 : (q11EdgeS005G005082F02AtanDown ^ 2) = N3.frac (2643131127125450550625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (129001139401686000002824198591946338949714346472525805078063098225875861912497072732041518058872222900390625 : Int) * (2643131127125450550625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (340966926987245686856780618960910987260116494831690154664003628472435404239804350734261089980673072384551082925856113433837890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082F02AtanP5 * (q11EdgeS005G005082F02AtanDown ^ 2)) = N3.frac (340966926987245686856780618960910987260116494831690154664003628472435404239804350734261089980673072384551082925856113433837890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (340966926987245686856780618960910987260116494831690154664003628472435404239804350734261089980673072384551082925856113433837890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (340966926987245686856780618960910987260116494831690154664003628472435404239804350734261089980673072384551082925856113433837890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082F02AtanP5 * (q11EdgeS005G005082F02AtanDown ^ 2)) = q11EdgeS005G005082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F02AtanDown ^ 2) 5 q11EdgeS005G005082F02AtanP5 q11EdgeS005G005082F02AtanP6 q11EdgeS005G005082F02AtanP5_exact hBridge19
def q11EdgeS005G005082F02AtanSeries : QI := ⟨((1444833004059085620505325567755120369145584855534635761341037026983835107543327216941245172120335282872051157158313910821051094193711673166744341648856258280475 : Rat) / (9009 * 2 ^ 520)), ((1444833004087209477491125779536040866496562572403845485368924261024283199452903988021739642569161862856695223681075713275218708695684930638079282088097130382309 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G005082F02AtanShifted : QI := ⟨((4301157510146118530487653083769904399223900626174799715199325608976150711573454608271071189869077769473837275959000432114078416905507308785805988439538886915402864618696253399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4301157510159529030559963137548093657929635671211179527212125623786445401869060979380221613390146372683435915602422008871489456721075807645874964092772567328621114617205973033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G005082F02AtanPositive : QI := ⟨((18860215468300967899413005490317304798999797142720747030675656702886171752315640673228384334309740978803240910395431085538739758738656287761228807885842376814863805114940039127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18860215468314378399559040484061834912972904252703926444594256038178471369332384474175479931260333864675198000693262838675581643897487758320602879199630760993125646876081479721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G005082F02AtanValue : QI := ⟨((351594491281 : Rat) / 274877906944), ((703188982563 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_925bd8f05f2c39d6 : q11EdgeS005G005082F02AtanSeries.lo = N3.frac (1444833004059085620505325567755120369145584855534635761341037026983835107543327216941245172120335282872051157158313910821051094193711673166744341648856258280475) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6aa75d47b5ceb4d7 : q11EdgeS005G005082F02AtanSeries.hi = N3.frac (1444833004087209477491125779536040866496562572403845485368924261024283199452903988021739642569161862856695223681075713275218708695684930638079282088097130382309) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F02AtanSeries_exact : atser q11EdgeS005G005082F02AtanRatio = q11EdgeS005G005082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G005082F02AtanRatio q11EdgeS005G005082F02AtanDown q11EdgeS005G005082F02AtanUp q11EdgeS005G005082F02AtanH0 q11EdgeS005G005082F02AtanP6 q11EdgeS005G005082F02AtanSeries
    q11EdgeS005G005082F02AtanDown_exact q11EdgeS005G005082F02AtanUp_exact q11EdgeS005G005082F02AtanH0_exact q11EdgeS005G005082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082F02AtanDown = N3.frac (51411391025) (1099511627776) := by simp only [q11EdgeS005G005082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082F02AtanUp = N3.frac (25705695513) (549755813888) := by simp only [q11EdgeS005G005082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G005082F02AtanH0 = N3.frac (1788196718375657615402730867281409736725014978447669083487342062110119312900912086321220912490861351365776842947414799340193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e4675fc05eca5c8a
  have hBridge7 : q11EdgeS005G005082F02AtanP6 = N3.frac (340966926987245686856780618960910987260116494831690154664003628472435404239804350734261089980673072384551082925856113433837890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f971b339e6ef5395
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (51411391025 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G005082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (51411391025 : Int) * (1788196718375657615402730867281409736725014978447669083487342062110119312900912086321220912490861351365776842947414799340193 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (91933680718032736506988859470641934688012047955955062750971113393073180604953118349008842087474979674125871075659555761750574321967825 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanH0) = N3.frac (91933680718032736506988859470641934688012047955955062750971113393073180604953118349008842087474979674125871075659555761750574321967825) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (51411391025 : Int) * (340966926987245686856780618960910987260116494831690154664003628472435404239804350734261089980673072384551082925856113433837890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (17529584009933913194738651574040923956248642502844414103073818035415200001426524345095342761439093017050284893388389730633795261383056640625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanP6) = N3.frac (17529584009933913194738651574040923956248642502844414103073818035415200001426524345095342761439093017050284893388389730633795261383056640625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (17529584009933913194738651574040923956248642502844414103073818035415200001426524345095342761439093017050284893388389730633795261383056640625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (17529584009933913194738651574040923956248642502844414103073818035415200001426524345095342761439093017050284893388389730633795261383056640625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanP6) / (13 : Rat)) = N3.frac (17529584009933913194738651574040923956248642502844414103073818035415200001426524345095342761439093017050284893388389730633795261383056640625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((91933680718032736506988859470641934688012047955955062750971113393073180604953118349008842087474979674125871075659555761750574321967825 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (17529584009933913194738651574040923956248642502844414103073818035415200001426524345095342761439093017050284893388389730633795261383056640625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1444833004059085620505325567755120369145584855534635761341037026983835107543327216941245172120335282872051157158313910821051094193711673166744341648856258280475 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanH0) - ((q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanP6) / (13 : Rat))) = N3.frac (1444833004059085620505325567755120369145584855534635761341037026983835107543327216941245172120335282872051157158313910821051094193711673166744341648856258280475) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((91933680718032736506988859470641934688012047955955062750971113393073180604953118349008842087474979674125871075659555761750574321967825 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (17529584009933913194738651574040923956248642502844414103073818035415200001426524345095342761439093017050284893388389730633795261383056640625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1444833004059085644801329005523524057053355937155356364701655535926193054403639014026712374097498025174196224512896832452745956430019839825184573925772762186725 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanH0) + ((q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanP6) / (13 : Rat))) = N3.frac (1444833004059085644801329005523524057053355937155356364701655535926193054403639014026712374097498025174196224512896832452745956430019839825184573925772762186725) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((25705695513 : Int) * 1099511627776 - (51411391025 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G005082F02AtanUp - q11EdgeS005G005082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1444833004059085644801329005523524057053355937155356364701655535926193054403639014026712374097498025174196224512896832452745956430019839825184573925772762186725 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1444833004087209477491125779536040866496562572403845485368924261024283199452903988021739642569161862856695223681075713275218708695684930638079282088097130382309 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanH0) + ((q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G005082F02AtanUp - q11EdgeS005G005082F02AtanDown)) = N3.frac (1444833004087209477491125779536040866496562572403845485368924261024283199452903988021739642569161862856695223681075713275218708695684930638079282088097130382309) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G005082F02AtanSeries.lo = N3.frac (1444833004059085620505325567755120369145584855534635761341037026983835107543327216941245172120335282872051157158313910821051094193711673166744341648856258280475) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_925bd8f05f2c39d6
  have hBridge52 : q11EdgeS005G005082F02AtanSeries.hi = N3.frac (1444833004087209477491125779536040866496562572403845485368924261024283199452903988021739642569161862856695223681075713275218708695684930638079282088097130382309) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6aa75d47b5ceb4d7
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1444833004059085620505325567755120369145584855534635761341037026983835107543327216941245172120335282872051157158313910821051094193711673166744341648856258280475 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1444833004059085620505325567755120369145584855534635761341037026983835107543327216941245172120335282872051157158313910821051094193711673166744341648856258280475 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanH0) - ((q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanP6) / (13 : Rat))) = q11EdgeS005G005082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1444833004087209477491125779536040866496562572403845485368924261024283199452903988021739642569161862856695223681075713275218708695684930638079282088097130382309 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1444833004087209477491125779536040866496562572403845485368924261024283199452903988021739642569161862856695223681075713275218708695684930638079282088097130382309 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanH0) + ((q11EdgeS005G005082F02AtanDown * q11EdgeS005G005082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G005082F02AtanUp - q11EdgeS005G005082F02AtanDown)) = q11EdgeS005G005082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_134a392a75762411 : q11EdgeS005G005082F02AtanShifted.lo = N3.frac (4301157510146118530487653083769904399223900626174799715199325608976150711573454608271071189869077769473837275959000432114078416905507308785805988439538886915402864618696253399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d57be85d9e3fc9f6 : q11EdgeS005G005082F02AtanShifted.hi = N3.frac (4301157510159529030559963137548093657929635671211179527212125623786445401869060979380221613390146372683435915602422008871489456721075807645874964092772567328621114617205973033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F02AtanShifted_exact : atanS q11EdgeS005G005082F02AtanReduced = q11EdgeS005G005082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G005082F02AtanReduced q11EdgeS005G005082F02AtanRatio q11EdgeS005G005082F02AtanIndex q11EdgeS005G005082F02AtanSeries q11EdgeS005G005082F02AtanShifted
    q11EdgeS005G005082F02AtanIndex_exact q11EdgeS005G005082F02AtanRatio_exact q11EdgeS005G005082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G005082F02AtanSeries.lo = N3.frac (1444833004059085620505325567755120369145584855534635761341037026983835107543327216941245172120335282872051157158313910821051094193711673166744341648856258280475) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_925bd8f05f2c39d6
  have hBridge9 : q11EdgeS005G005082F02AtanSeries.hi = N3.frac (1444833004087209477491125779536040866496562572403845485368924261024283199452903988021739642569161862856695223681075713275218708695684930638079282088097130382309) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6aa75d47b5ceb4d7
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1444833004059085620505325567755120369145584855534635761341037026983835107543327216941245172120335282872051157158313910821051094193711673166744341648856258280475 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4301157510146118530487653083769904399223900626174799715199325608976150711573454608271071189869077769473837275959000432114078416905507308785805988439538886915402864618696253399 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G005082F02AtanSeries.lo) = N3.frac (4301157510146118530487653083769904399223900626174799715199325608976150711573454608271071189869077769473837275959000432114078416905507308785805988439538886915402864618696253399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1444833004087209477491125779536040866496562572403845485368924261024283199452903988021739642569161862856695223681075713275218708695684930638079282088097130382309 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4301157510159529030559963137548093657929635671211179527212125623786445401869060979380221613390146372683435915602422008871489456721075807645874964092772567328621114617205973033 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G005082F02AtanSeries.hi) = N3.frac (4301157510159529030559963137548093657929635671211179527212125623786445401869060979380221613390146372683435915602422008871489456721075807645874964092772567328621114617205973033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G005082F02AtanShifted.lo = N3.frac (4301157510146118530487653083769904399223900626174799715199325608976150711573454608271071189869077769473837275959000432114078416905507308785805988439538886915402864618696253399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_134a392a75762411
  have hBridge21 : q11EdgeS005G005082F02AtanShifted.hi = N3.frac (4301157510159529030559963137548093657929635671211179527212125623786445401869060979380221613390146372683435915602422008871489456721075807645874964092772567328621114617205973033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d57be85d9e3fc9f6
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4301157510146118530487653083769904399223900626174799715199325608976150711573454608271071189869077769473837275959000432114078416905507308785805988439538886915402864618696253399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4301157510146118530487653083769904399223900626174799715199325608976150711573454608271071189869077769473837275959000432114078416905507308785805988439538886915402864618696253399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G005082F02AtanSeries.lo) = q11EdgeS005G005082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4301157510159529030559963137548093657929635671211179527212125623786445401869060979380221613390146372683435915602422008871489456721075807645874964092772567328621114617205973033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4301157510159529030559963137548093657929635671211179527212125623786445401869060979380221613390146372683435915602422008871489456721075807645874964092772567328621114617205973033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G005082F02AtanSeries.hi) = q11EdgeS005G005082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G005082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f596d9da8619373c : q11EdgeS005G005082F02AtanPositive.lo = N3.frac (18860215468300967899413005490317304798999797142720747030675656702886171752315640673228384334309740978803240910395431085538739758738656287761228807885842376814863805114940039127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e5f66cadb6677c08 : q11EdgeS005G005082F02AtanPositive.hi = N3.frac (18860215468314378399559040484061834912972904252703926444594256038178471369332384474175479931260333864675198000693262838675581643897487758320602879199630760993125646876081479721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F02AtanPositive_exact : atanP q11EdgeS005G005082F02AtanMagnitude = q11EdgeS005G005082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G005082F02AtanMagnitude q11EdgeS005G005082F02AtanReduced q11EdgeS005G005082F02AtanShifted q11EdgeS005G005082F02AtanPositive
    q11EdgeS005G005082F02AtanReduced_exact q11EdgeS005G005082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082F02AtanMagnitude = N3.frac (1348731849832019873101) (404981560470000000000) := by simp only [q11EdgeS005G005082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 404981560470000000000 < (1348731849832019873101 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G005082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G005082F02AtanShifted.lo = N3.frac (4301157510146118530487653083769904399223900626174799715199325608976150711573454608271071189869077769473837275959000432114078416905507308785805988439538886915402864618696253399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_134a392a75762411
  have hBridge24 : q11EdgeS005G005082F02AtanShifted.hi = N3.frac (4301157510159529030559963137548093657929635671211179527212125623786445401869060979380221613390146372683435915602422008871489456721075807645874964092772567328621114617205973033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d57be85d9e3fc9f6
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4301157510159529030559963137548093657929635671211179527212125623786445401869060979380221613390146372683435915602422008871489456721075807645874964092772567328621114617205973033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18860215468300967899413005490317304798999797142720747030675656702886171752315640673228384334309740978803240910395431085538739758738656287761228807885842376814863805114940039127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G005082F02AtanShifted.hi) = N3.frac (18860215468300967899413005490317304798999797142720747030675656702886171752315640673228384334309740978803240910395431085538739758738656287761228807885842376814863805114940039127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4301157510146118530487653083769904399223900626174799715199325608976150711573454608271071189869077769473837275959000432114078416905507308785805988439538886915402864618696253399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18860215468314378399559040484061834912972904252703926444594256038178471369332384474175479931260333864675198000693262838675581643897487758320602879199630760993125646876081479721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G005082F02AtanShifted.lo) = N3.frac (18860215468314378399559040484061834912972904252703926444594256038178471369332384474175479931260333864675198000693262838675581643897487758320602879199630760993125646876081479721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G005082F02AtanPositive.lo = N3.frac (18860215468300967899413005490317304798999797142720747030675656702886171752315640673228384334309740978803240910395431085538739758738656287761228807885842376814863805114940039127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f596d9da8619373c
  have hBridge46 : q11EdgeS005G005082F02AtanPositive.hi = N3.frac (18860215468314378399559040484061834912972904252703926444594256038178471369332384474175479931260333864675198000693262838675581643897487758320602879199630760993125646876081479721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5f66cadb6677c08
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18860215468300967899413005490317304798999797142720747030675656702886171752315640673228384334309740978803240910395431085538739758738656287761228807885842376814863805114940039127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18860215468300967899413005490317304798999797142720747030675656702886171752315640673228384334309740978803240910395431085538739758738656287761228807885842376814863805114940039127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G005082F02AtanShifted.hi) = q11EdgeS005G005082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18860215468314378399559040484061834912972904252703926444594256038178471369332384474175479931260333864675198000693262838675581643897487758320602879199630760993125646876081479721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18860215468314378399559040484061834912972904252703926444594256038178471369332384474175479931260333864675198000693262838675581643897487758320602879199630760993125646876081479721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G005082F02AtanShifted.lo) = q11EdgeS005G005082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G005082F02AtanValue_exact : atanI q11EdgeS005G005082F02AtanArgument = q11EdgeS005G005082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G005082F02AtanArgument q11EdgeS005G005082F02AtanMagnitude q11EdgeS005G005082F02AtanPositive q11EdgeS005G005082F02AtanValue
    q11EdgeS005G005082F02AtanMagnitude_exact q11EdgeS005G005082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082F02AtanArgument = N3.frac (1348731849832019873101) (404981560470000000000) := by simp only [q11EdgeS005G005082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 404981560470000000000 ≤ (1348731849832019873101 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G005082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082F02AtanPositive.lo = N3.frac (18860215468300967899413005490317304798999797142720747030675656702886171752315640673228384334309740978803240910395431085538739758738656287761228807885842376814863805114940039127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f596d9da8619373c
  have hBridge10 : q11EdgeS005G005082F02AtanPositive.hi = N3.frac (18860215468314378399559040484061834912972904252703926444594256038178471369332384474175479931260333864675198000693262838675581643897487758320602879199630760993125646876081479721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5f66cadb6677c08
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1406377965124 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18860215468300967899413005490317304798999797142720747030675656702886171752315640673228384334309740978803240910395431085538739758738656287761228807885842376814863805114940039127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7388727537412771386806117391139318249877616741711511640009082771353759158959168016491466388506525185690708516750278051372112697600556123312907568875704745672957197164899991552 rfl
  have hInt13 : (18860215468300967899413005490317304798999797142720747030675656702886171752315640673228384334309740978803240910395431085538739758738656287761228807885842376814863805114940039127 : Int) * 1099511627776 < ((1406377965124 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7356260455855399666668295598220602131282247354689473704218403196235275526945688515980223742375510090195460551902316288488906434510384629695810783650639446327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS005G005082F02AtanPositive.lo) = N3.frac (1406377965124) 1099511627776 := root129_rdn_cert (1406377965124 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1406377965126 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18860215468314378399559040484061834912972904252703926444594256038178471369332384474175479931260333864675198000693262838675581643897487758320602879199630760993125646876081479721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7388740389001822017637987512601199054722410022803352204969553468146090099552721746648582050985423373998146982966498938434340062282821776215962377390882342813317128443444330495 rfl
  have hInt17 : (18860215468314378399559040484061834912972904252703926444594256038178471369332384474175479931260333864675198000693262838675581643897487758320602879199630760993125646876081479721 : Int) * 1099511627776 ≤ (1406377965126 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7356247604266349035836425476758721326437454073597633139257932499442944586352134785823108079896611901888022085686095401426679069828118976792755975135461849186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS005G005082F02AtanPositive.hi) = N3.frac (1406377965126) 1099511627776 := root129_rup_cert (1406377965126 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G005082F02AtanValue.lo = N3.frac (351594491281) (274877906944) := by simp only [q11EdgeS005G005082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G005082F02AtanValue.hi = N3.frac (703188982563) (549755813888) := by simp only [q11EdgeS005G005082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1406377965124 : Int) * 274877906944 = (351594491281 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G005082F02AtanPositive.lo) = q11EdgeS005G005082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1406377965126 : Int) * 549755813888 = (703188982563 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G005082F02AtanPositive.hi) = q11EdgeS005G005082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G005082F02 : EV := ⟨⟨((3154880222933 : Rat) / 1099511627776), ((3154880222941 : Rat) / 1099511627776)⟩, ⟨((3021671306417 : Rat) / 2199023255552), ((3021671306419 : Rat) / 2199023255552)⟩, ⟨((351594491281 : Rat) / 274877906944), ((703188982563 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G005082F02AtU_exact : edge q11EdgeS005G005082F02U q11EdgeS005G005082Y = q11EdgeS005G005082F02 := by
  refine q11Edge082_exact q11EdgeS005G005082F02U q11EdgeS005G005082Y q11EdgeS005G005082F02LogArgument q11EdgeS005G005082F02AtanArgument q11EdgeS005G005082F02LogValue q11EdgeS005G005082F02AtanValue q11EdgeS005G005082F02
    q11EdgeS005G005082F02LogArgument_exact q11EdgeS005G005082F02AtanArgument_exact q11EdgeS005G005082F02LogValue_exact q11EdgeS005G005082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082F02U = N3.frac (1348731849832019873101) (356375797868763245000) := by simp only [q11EdgeS005G005082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 356375797868763245000 ≤ (1348731849832019873101 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G005082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (71275159573752649 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 71275159573752649 ≤ (80996312094000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G005082F02LogValue.lo = N3.frac (3021671306417) (1099511627776) := by simp only [q11EdgeS005G005082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G005082F02LogValue.hi = N3.frac (3021671306419) (1099511627776) := by simp only [q11EdgeS005G005082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3021671306417 : Int) * (2199023255552 : Int) = (3021671306417 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F02LogValue.lo) = N3.frac (3021671306417) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3021671306419 : Int) * (2199023255552 : Int) = (3021671306419 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F02LogValue.hi) = N3.frac (3021671306419) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G005082F02AtanValue.lo = N3.frac (351594491281) (274877906944) := by simp only [q11EdgeS005G005082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G005082F02AtanValue.hi = N3.frac (703188982563) (549755813888) := by simp only [q11EdgeS005G005082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3021671306417 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (822648050865 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F02LogValue.lo) - (1 : Rat)) = N3.frac (822648050865) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (156735733445861850853563957248000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1348731849832019873101 : Int) * (822648050865 : Int) * (156735733445861850853563957248000 : Int) = (221906325480771405254496458656473 : Int) * 356375797868763245000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F02LogValue.lo) - (1 : Rat))) = N3.frac (221906325480771405254496458656473) (156735733445861850853563957248000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (153062239693224463724183552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (80996312094000000 : Int) * (351594491281 : Int) * (153062239693224463724183552 : Int) = (222483258955679983221984375 : Int) * 71275159573752649 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G005082Y * q11EdgeS005G005082F02AtanValue.lo) = N3.frac (222483258955679983221984375) (153062239693224463724183552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (156735733445861850853563957248000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (153062239693224463724183552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (156735733445861850853563957248000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((221906325480771405254496458656473 : Int) * 153062239693224463724183552 + (222483258955679983221984375 : Int) * 156735733445861850853563957248000) * (156735733445861850853563957248000 : Int) = (449729182651387708073808458656473 : Int) * 156735733445861850853563957248000 * 153062239693224463724183552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082F02AtanValue.lo)) = N3.frac (449729182651387708073808458656473) (156735733445861850853563957248000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3021671306419 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (822648050867 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F02LogValue.hi) - (1 : Rat)) = N3.frac (822648050867) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1348731849832019873101 : Int) * (822648050867 : Int) * (783678667229309254267819786240000 : Int) = (1109531627406554489972146333028567 : Int) * 356375797868763245000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F02LogValue.hi) - (1 : Rat))) = N3.frac (1109531627406554489972146333028567) (783678667229309254267819786240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (306124479386448927448367104 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (80996312094000000 : Int) * (703188982563 : Int) * (306124479386448927448367104 : Int) = (444966517911992750132203125 : Int) * 71275159573752649 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G005082Y * q11EdgeS005G005082F02AtanValue.hi) = N3.frac (444966517911992750132203125) (306124479386448927448367104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (306124479386448927448367104 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1109531627406554489972146333028567 : Int) * 306124479386448927448367104 + (444966517911992750132203125 : Int) * 783678667229309254267819786240000) * (783678667229309254267819786240000 : Int) = (2248645913261255930310586333028567 : Int) * 783678667229309254267819786240000 * 306124479386448927448367104 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082F02AtanValue.hi)) = N3.frac (2248645913261255930310586333028567) (783678667229309254267819786240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (156735733445861850853563957248000 : Nat) := by decide +kernel
  have hInt79 : (3154880222933 : Int) * 156735733445861850853563957248000 ≤ (449729182651387708073808458656473 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (449729182651387708073808458656473 : Int) * 1099511627776 < ((3154880222933 : Int)+1) * 156735733445861850853563957248000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082F02AtanValue.lo))) = N3.frac (3154880222933) 1099511627776 := root129_rdn_cert (3154880222933 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (783678667229309254267819786240000 : Nat) := by decide +kernel
  have hInt83 : ((3154880222941 : Int)-1) * 783678667229309254267819786240000 < (2248645913261255930310586333028567 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (2248645913261255930310586333028567 : Int) * 1099511627776 ≤ (3154880222941 : Int) * 783678667229309254267819786240000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082F02AtanValue.hi))) = N3.frac (3154880222941) 1099511627776 := root129_rup_cert (3154880222941 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G005082F02.g.lo = N3.frac (3154880222933) (1099511627776) := by simp only [q11EdgeS005G005082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (3154880222933 : Int) * 1099511627776 = (3154880222933 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082F02AtanValue.lo))) = q11EdgeS005G005082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G005082F02.g.hi = N3.frac (3154880222941) (1099511627776) := by simp only [q11EdgeS005G005082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3154880222941 : Int) * 1099511627776 = (3154880222941 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082F02AtanValue.hi))) = q11EdgeS005G005082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G005082F02.l.lo = N3.frac (3021671306417) (2199023255552) := by simp only [q11EdgeS005G005082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3021671306417 : Int) * 2199023255552 = (3021671306417 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F02LogValue.lo) = q11EdgeS005G005082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G005082F02.l.hi = N3.frac (3021671306419) (2199023255552) := by simp only [q11EdgeS005G005082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3021671306419 : Int) * 2199023255552 = (3021671306419 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F02LogValue.hi) = q11EdgeS005G005082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G005082F02.a.lo = N3.frac (351594491281) (274877906944) := by simp only [q11EdgeS005G005082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (351594491281 : Int) * 274877906944 = (351594491281 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G005082F02AtanValue.lo = q11EdgeS005G005082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G005082F02.a.hi = N3.frac (703188982563) (549755813888) := by simp only [q11EdgeS005G005082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (703188982563 : Int) * 549755813888 = (703188982563 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G005082F02AtanValue.hi = q11EdgeS005G005082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G005082F02_exact : edge (q11EdgeS005G005082X + frequencyEdge 2) q11EdgeS005G005082Y = q11EdgeS005G005082F02 := by
  rw [q11EdgeS005G005082F02U_exact]
  exact q11EdgeS005G005082F02AtU_exact

end Li2Lean.P0.Q11Data
end
