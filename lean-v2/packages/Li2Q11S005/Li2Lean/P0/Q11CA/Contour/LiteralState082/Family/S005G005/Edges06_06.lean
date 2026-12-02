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

def q11EdgeS005G005082P06U : Rat := ((101416557291348515601 : Rat) / 356375797868763245000)
def q11EdgeS005G005082P06LogArgument : Rat := ((174295382413545642384412369056906140391201 : Rat) / 127003709306597597437112105862930025000000)
def q11EdgeS005G005082P06AtanArgument : Rat := ((33805519097116171867 : Rat) / 134993853490000000000)
theorem q11EdgeS005G005082P06U_exact : q11EdgeS005G005082X - pinnedEdge 6 = q11EdgeS005G005082P06U := by
  have hBridge1 : q11EdgeS005G005082X = N3.frac (457792355160111760601) (356375797868763245000) := by simp only [q11EdgeS005G005082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((457792355160111760601 : Int) * 32 - (32 : Int) * 356375797868763245000) * (356375797868763245000 : Int) = (101416557291348515601 : Int) * 356375797868763245000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G005082X - pinnedEdge 6) = N3.frac (101416557291348515601) (356375797868763245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G005082P06U = N3.frac (101416557291348515601) (356375797868763245000) := by simp only [q11EdgeS005G005082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (101416557291348515601 : Int) * 356375797868763245000 = (101416557291348515601 : Int) * 356375797868763245000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G005082X - pinnedEdge 6) = q11EdgeS005G005082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G005082P06LogArgument_exact : q11EdgeS005G005082P06U ^ 2 + q11EdgeS005G005082Y ^ 2 = q11EdgeS005G005082P06LogArgument := by
  have hBridge1 : q11EdgeS005G005082P06U = N3.frac (101416557291348515601) (356375797868763245000) := by simp only [q11EdgeS005G005082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (101416557291348515601 : Int) * (101416557291348515601 : Int) * (127003709306597597437112105862930025000000 : Int) = (10285318092829375763512369056906140391201 : Int) * 356375797868763245000 * 356375797868763245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P06U * q11EdgeS005G005082P06U) = N3.frac (10285318092829375763512369056906140391201) (127003709306597597437112105862930025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P06U ^ 2) = (q11EdgeS005G005082P06U * q11EdgeS005G005082P06U) := pow_two q11EdgeS005G005082P06U
  have hBridge8 : (q11EdgeS005G005082P06U ^ 2) = N3.frac (10285318092829375763512369056906140391201) (127003709306597597437112105862930025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((10285318092829375763512369056906140391201 : Int) * 5080148372263903897484484234517201 + (6560402572828650664836000000000000 : Int) * 127003709306597597437112105862930025000000) * (127003709306597597437112105862930025000000 : Int) = (174295382413545642384412369056906140391201 : Int) * 127003709306597597437112105862930025000000 * 5080148372263903897484484234517201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G005082P06U ^ 2) + (q11EdgeS005G005082Y ^ 2)) = N3.frac (174295382413545642384412369056906140391201) (127003709306597597437112105862930025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G005082P06LogArgument = N3.frac (174295382413545642384412369056906140391201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (174295382413545642384412369056906140391201 : Int) * 127003709306597597437112105862930025000000 = (174295382413545642384412369056906140391201 : Int) * 127003709306597597437112105862930025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G005082P06U ^ 2) + (q11EdgeS005G005082Y ^ 2)) = q11EdgeS005G005082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G005082P06AtanArgument_exact : q11EdgeS005G005082P06U / q11EdgeS005G005082Y = q11EdgeS005G005082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G005082P06U = N3.frac (101416557291348515601) (356375797868763245000) := by simp only [q11EdgeS005G005082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082Y = N3.frac (80996312094000000) (71275159573752649) := by simp only [q11EdgeS005G005082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (134993853490000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (80996312094000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (101416557291348515601 : Int) * 71275159573752649 * (134993853490000000000 : Int) = (33805519097116171867 : Int) * 356375797868763245000 * (80996312094000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P06U / q11EdgeS005G005082Y) = N3.frac (33805519097116171867) (134993853490000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G005082P06AtanArgument = N3.frac (33805519097116171867) (134993853490000000000) := by simp only [q11EdgeS005G005082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (134993853490000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (134993853490000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (33805519097116171867 : Int) * 134993853490000000000 = (33805519097116171867 : Int) * 134993853490000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G005082P06U / q11EdgeS005G005082Y) = q11EdgeS005G005082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G005082P06LogK : Int := 1
def q11EdgeS005G005082P06LogDown : Rat := ((754465364349 : Rat) / 1099511627776)
def q11EdgeS005G005082P06LogUp : Rat := ((377232682175 : Rat) / 549755813888)
def q11EdgeS005G005082P06LogY : Rat := ((-345046263427 : Rat) / 1853976992125)
theorem q11EdgeS005G005082P06LogK_exact : logRed q11EdgeS005G005082P06LogArgument = q11EdgeS005G005082P06LogK := by
  have hBridge1 : q11EdgeS005G005082P06LogArgument = N3.frac (174295382413545642384412369056906140391201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (127003709306597597437112105862930025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (40380516622382433976404317215213094048801 : Int) * 174295382413545642384412369056906140391201 + (-55416787629123719699026634932158713595725 : Int) * 127003709306597597437112105862930025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G005082P06LogArgument.num = (174295382413545642384412369056906140391201 : Int) ∧ q11EdgeS005G005082P06LogArgument.den = (127003709306597597437112105862930025000000 : Nat) := N3.canonical hInt2 (40380516622382433976404317215213094048801) (-55416787629123719699026634932158713595725) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 174295382413545642384412369056906140391201 := by decide +kernel
  have hInt6 : (174295382413545642384412369056906140391201 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 174295382413545642384412369056906140391201 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (174295382413545642384412369056906140391201 : Int) * 1 * (254007418613195194874224211725860050000000 : Int) = (174295382413545642384412369056906140391201 : Int) * 127003709306597597437112105862930025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082P06LogArgument / pow2z (1 : Int)) = N3.frac (174295382413545642384412369056906140391201) (254007418613195194874224211725860050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (174295382413545642384412369056906140391201 : Int) * 3 ≤ (4 : Int) * 254007418613195194874224211725860050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G005082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (254007418613195194874224211725860050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 254007418613195194874224211725860050000000 ≤ (174295382413545642384412369056906140391201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G005082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G005082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G005082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 174295382413545642384412369056906140391201 : Int) - (Nat.log2 127003709306597597437112105862930025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G005082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G005082P06LogDown_exact : rdn (q11EdgeS005G005082P06LogArgument / pow2z q11EdgeS005G005082P06LogK) = q11EdgeS005G005082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G005082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G005082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G005082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P06LogArgument = N3.frac (174295382413545642384412369056906140391201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (254007418613195194874224211725860050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (174295382413545642384412369056906140391201 : Int) * 1 * (254007418613195194874224211725860050000000 : Int) = (174295382413545642384412369056906140391201 : Int) * 127003709306597597437112105862930025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P06LogArgument / pow2z q11EdgeS005G005082P06LogK) = N3.frac (174295382413545642384412369056906140391201) (254007418613195194874224211725860050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (254007418613195194874224211725860050000000 : Nat) := by decide +kernel
  have hInt17 : (754465364349 : Int) * 254007418613195194874224211725860050000000 ≤ (174295382413545642384412369056906140391201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (174295382413545642384412369056906140391201 : Int) * 1099511627776 < ((754465364349 : Int)+1) * 254007418613195194874224211725860050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G005082P06LogArgument / pow2z q11EdgeS005G005082P06LogK)) = N3.frac (754465364349) 1099511627776 := root129_rdn_cert (754465364349 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G005082P06LogDown = N3.frac (754465364349) (1099511627776) := by simp only [q11EdgeS005G005082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (754465364349 : Int) * 1099511627776 = (754465364349 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G005082P06LogArgument / pow2z q11EdgeS005G005082P06LogK)) = q11EdgeS005G005082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G005082P06LogUp_exact : rup (q11EdgeS005G005082P06LogArgument / pow2z q11EdgeS005G005082P06LogK) = q11EdgeS005G005082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G005082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G005082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G005082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P06LogArgument = N3.frac (174295382413545642384412369056906140391201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (254007418613195194874224211725860050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (174295382413545642384412369056906140391201 : Int) * 1 * (254007418613195194874224211725860050000000 : Int) = (174295382413545642384412369056906140391201 : Int) * 127003709306597597437112105862930025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P06LogArgument / pow2z q11EdgeS005G005082P06LogK) = N3.frac (174295382413545642384412369056906140391201) (254007418613195194874224211725860050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (254007418613195194874224211725860050000000 : Nat) := by decide +kernel
  have hInt17 : ((754465364350 : Int)-1) * 254007418613195194874224211725860050000000 < (174295382413545642384412369056906140391201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (174295382413545642384412369056906140391201 : Int) * 1099511627776 ≤ (754465364350 : Int) * 254007418613195194874224211725860050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G005082P06LogArgument / pow2z q11EdgeS005G005082P06LogK)) = N3.frac (754465364350) 1099511627776 := root129_rup_cert (754465364350 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G005082P06LogUp = N3.frac (377232682175) (549755813888) := by simp only [q11EdgeS005G005082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (754465364350 : Int) * 549755813888 = (377232682175 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G005082P06LogArgument / pow2z q11EdgeS005G005082P06LogK)) = q11EdgeS005G005082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G005082P06LogY_exact : logCoordinate q11EdgeS005G005082P06LogDown = q11EdgeS005G005082P06LogY := by
  have hBridge1 : q11EdgeS005G005082P06LogDown = N3.frac (754465364349) (1099511627776) := by simp only [q11EdgeS005G005082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((754465364349 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-345046263427 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G005082P06LogDown - (1 : Rat)) = N3.frac (-345046263427) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((754465364349 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1853976992125 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G005082P06LogDown + (1 : Rat)) = N3.frac (1853976992125) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1853976992125 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1853976992125 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-345046263427 : Int) * 1099511627776 * (1853976992125 : Int) = (-345046263427 : Int) * 1099511627776 * (1853976992125 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G005082P06LogDown - (1 : Rat)) / (q11EdgeS005G005082P06LogDown + (1 : Rat))) = N3.frac (-345046263427) (1853976992125) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G005082P06LogDown = ((q11EdgeS005G005082P06LogDown - (1 : Rat)) / (q11EdgeS005G005082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G005082P06LogDown = N3.frac (-345046263427) (1853976992125) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G005082P06LogY = N3.frac (-345046263427) (1853976992125) := by simp only [q11EdgeS005G005082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1853976992125 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1853976992125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-345046263427 : Int) * 1853976992125 = (-345046263427 : Int) * 1853976992125 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G005082P06LogDown = q11EdgeS005G005082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G005082P06LogH0 : Rat := ((336409167702349381263900221500052193413389754162560574748144174161815333668199278755396491826609226261067899215785585956770012 : Rat) / 332488506407750125016234442996413794735675852546192265384074878527526500461648089098315799958507478999306447803974151611328125)
def q11EdgeS005G005082P06LogH1 : Rat := ((32930980962769125160411107159904133124737183813736026002490137738718946043742139906763577190245464103 : Rat) / 96731507615548871008036593943404462210115864758160538786611217778921686416095818522751331329345703125)
def q11EdgeS005G005082P06LogH2 : Rat := ((5771567653370394734226264517655014458898027274075083822587742552546202692832 : Rat) / 28142279763806244587831103378864767453924027068837224011707789752960205078125)
def q11EdgeS005G005082P06LogH3 : Rat := ((1202044332368426958806440157656911646796373529505183 : Rat) / 8187486474955263558683763093092477517836419189453125)
def q11EdgeS005G005082P06LogH4 : Rat := ((38881049875761897532230836 : Rat) / 340285838045557368889546875)
def q11EdgeS005G005082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G005082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G005082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G005082P06LogP1 : Rat := ((119056923904934677784329 : Rat) / 3437230687328862312015625)
def q11EdgeS005G005082P06LogP2 : Rat := ((14174551129705406324904107775961350168637980241 : Rat) / 11814554797915243230423900567233012291250244140625)
def q11EdgeS005G005082P06LogP3 : Rat := ((1687578455235942432805279832657899181622055755580554438739375561443289 : Rat) / 40609350308522719462959745135446994883007254067586181835076175689697265625)
def q11EdgeS005G005082P06LogP4 : Rat := ((200917899728632810679644121468195989848762480482317658585027400507109220598139079763906418081 : Rat) / 139583705072942093806690611750944389913587106433132090601170588425572419070845336973667144775390625)
def q11EdgeS005G005082P06LogP5 : Rat := ((23920667099131132288394423397286404215658194277586142986772858312318837983729133120781467426421141759501651824052649 : Rat) / 479781394527777958176384477628302734106314361538516977466197515912736652902811095379965079305205597401596605777740478515625)
def q11EdgeS005G005082P06LogP6 : Rat := ((2847921042576529757500619743277026077899217614583948564496846713535627597175896613881605080299096504636917428792352449392742827316763137521 : Rat) / 1649119332480314290432557077052488771106487165186069112372073339058254182211838627710996373903755576057820536935265164002790697850286960601806640625)
theorem q11EdgeS005G005082P06LogH6_exact : hsum (q11EdgeS005G005082P06LogY ^ 2) 6 0 = q11EdgeS005G005082P06LogH6 := by
  have hBridge1 : q11EdgeS005G005082P06LogY = N3.frac (-345046263427) (1853976992125) := by simp only [q11EdgeS005G005082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1853976992125 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1853976992125 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3437230687328862312015625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-345046263427 : Int) * (-345046263427 : Int) * (3437230687328862312015625 : Int) = (119056923904934677784329 : Int) * 1853976992125 * 1853976992125 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogY) = N3.frac (119056923904934677784329) (3437230687328862312015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P06LogY ^ 2) = (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogY) := pow_two q11EdgeS005G005082P06LogY
  have hBridge8 : (q11EdgeS005G005082P06LogY ^ 2) = N3.frac (119056923904934677784329) (3437230687328862312015625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G005082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G005082P06LogH5_exact : hsum (q11EdgeS005G005082P06LogY ^ 2) 5 1 = q11EdgeS005G005082P06LogH5 := by
  have hBridge1 : q11EdgeS005G005082P06LogY = N3.frac (-345046263427) (1853976992125) := by simp only [q11EdgeS005G005082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1853976992125 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1853976992125 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3437230687328862312015625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-345046263427 : Int) * (-345046263427 : Int) * (3437230687328862312015625 : Int) = (119056923904934677784329 : Int) * 1853976992125 * 1853976992125 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogY) = N3.frac (119056923904934677784329) (3437230687328862312015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P06LogY ^ 2) = (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogY) := pow_two q11EdgeS005G005082P06LogY
  have hBridge8 : (q11EdgeS005G005082P06LogY ^ 2) = N3.frac (119056923904934677784329) (3437230687328862312015625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3437230687328862312015625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (119056923904934677784329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3437230687328862312015625 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P06LogY ^ 2) * q11EdgeS005G005082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G005082P06LogY ^ 2) * q11EdgeS005G005082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G005082P06LogY ^ 2) * q11EdgeS005G005082P06LogH6)) = q11EdgeS005G005082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P06LogY ^ 2) 5 0 q11EdgeS005G005082P06LogH6 q11EdgeS005G005082P06LogH5 q11EdgeS005G005082P06LogH6_exact hBridge32
theorem q11EdgeS005G005082P06LogH4_exact : hsum (q11EdgeS005G005082P06LogY ^ 2) 4 2 = q11EdgeS005G005082P06LogH4 := by
  have hBridge1 : q11EdgeS005G005082P06LogY = N3.frac (-345046263427) (1853976992125) := by simp only [q11EdgeS005G005082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1853976992125 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1853976992125 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3437230687328862312015625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-345046263427 : Int) * (-345046263427 : Int) * (3437230687328862312015625 : Int) = (119056923904934677784329 : Int) * 1853976992125 * 1853976992125 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogY) = N3.frac (119056923904934677784329) (3437230687328862312015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P06LogY ^ 2) = (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogY) := pow_two q11EdgeS005G005082P06LogY
  have hBridge8 : (q11EdgeS005G005082P06LogY ^ 2) = N3.frac (119056923904934677784329) (3437230687328862312015625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P06LogH4 = N3.frac (38881049875761897532230836) (340285838045557368889546875) := by simp only [q11EdgeS005G005082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3437230687328862312015625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (37809537560617485432171875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (119056923904934677784329 : Int) * (1 : Int) * (37809537560617485432171875 : Int) = (119056923904934677784329 : Int) * 3437230687328862312015625 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P06LogY ^ 2) * q11EdgeS005G005082P06LogH5) = N3.frac (119056923904934677784329) (37809537560617485432171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37809537560617485432171875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (340285838045557368889546875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 37809537560617485432171875 + (119056923904934677784329 : Int) * 9) * (340285838045557368889546875 : Int) = (38881049875761897532230836 : Int) * 9 * 37809537560617485432171875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G005082P06LogY ^ 2) * q11EdgeS005G005082P06LogH5)) = N3.frac (38881049875761897532230836) (340285838045557368889546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (340285838045557368889546875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (340285838045557368889546875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (38881049875761897532230836 : Int) * 340285838045557368889546875 = (38881049875761897532230836 : Int) * 340285838045557368889546875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G005082P06LogY ^ 2) * q11EdgeS005G005082P06LogH5)) = q11EdgeS005G005082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P06LogY ^ 2) 4 1 q11EdgeS005G005082P06LogH5 q11EdgeS005G005082P06LogH4 q11EdgeS005G005082P06LogH5_exact hBridge32
theorem q11EdgeS005G005082P06LogH3_exact : hsum (q11EdgeS005G005082P06LogY ^ 2) 3 3 = q11EdgeS005G005082P06LogH3 := by
  have hBridge1 : q11EdgeS005G005082P06LogY = N3.frac (-345046263427) (1853976992125) := by simp only [q11EdgeS005G005082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1853976992125 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1853976992125 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3437230687328862312015625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-345046263427 : Int) * (-345046263427 : Int) * (3437230687328862312015625 : Int) = (119056923904934677784329 : Int) * 1853976992125 * 1853976992125 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogY) = N3.frac (119056923904934677784329) (3437230687328862312015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P06LogY ^ 2) = (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogY) := pow_two q11EdgeS005G005082P06LogY
  have hBridge8 : (q11EdgeS005G005082P06LogY ^ 2) = N3.frac (119056923904934677784329) (3437230687328862312015625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P06LogH3 = N3.frac (1202044332368426958806440157656911646796373529505183) (8187486474955263558683763093092477517836419189453125) := by simp only [q11EdgeS005G005082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P06LogH4 = N3.frac (38881049875761897532230836) (340285838045557368889546875) := by simp only [q11EdgeS005G005082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3437230687328862312015625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (340285838045557368889546875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1169640924993609079811966156156068216833774169921875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (119056923904934677784329 : Int) * (38881049875761897532230836 : Int) * (1169640924993609079811966156156068216833774169921875 : Int) = (4629058196402554142067714500120489994657051369044 : Int) * 3437230687328862312015625 * 340285838045557368889546875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P06LogY ^ 2) * q11EdgeS005G005082P06LogH4) = N3.frac (4629058196402554142067714500120489994657051369044) (1169640924993609079811966156156068216833774169921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1169640924993609079811966156156068216833774169921875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8187486474955263558683763093092477517836419189453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1169640924993609079811966156156068216833774169921875 + (4629058196402554142067714500120489994657051369044 : Int) * 7) * (8187486474955263558683763093092477517836419189453125 : Int) = (1202044332368426958806440157656911646796373529505183 : Int) * 7 * 1169640924993609079811966156156068216833774169921875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G005082P06LogY ^ 2) * q11EdgeS005G005082P06LogH4)) = N3.frac (1202044332368426958806440157656911646796373529505183) (8187486474955263558683763093092477517836419189453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8187486474955263558683763093092477517836419189453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8187486474955263558683763093092477517836419189453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1202044332368426958806440157656911646796373529505183 : Int) * 8187486474955263558683763093092477517836419189453125 = (1202044332368426958806440157656911646796373529505183 : Int) * 8187486474955263558683763093092477517836419189453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G005082P06LogY ^ 2) * q11EdgeS005G005082P06LogH4)) = q11EdgeS005G005082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P06LogY ^ 2) 3 2 q11EdgeS005G005082P06LogH4 q11EdgeS005G005082P06LogH3 q11EdgeS005G005082P06LogH4_exact hBridge32
theorem q11EdgeS005G005082P06LogH2_exact : hsum (q11EdgeS005G005082P06LogY ^ 2) 2 4 = q11EdgeS005G005082P06LogH2 := by
  have hBridge1 : q11EdgeS005G005082P06LogY = N3.frac (-345046263427) (1853976992125) := by simp only [q11EdgeS005G005082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1853976992125 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1853976992125 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3437230687328862312015625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-345046263427 : Int) * (-345046263427 : Int) * (3437230687328862312015625 : Int) = (119056923904934677784329 : Int) * 1853976992125 * 1853976992125 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogY) = N3.frac (119056923904934677784329) (3437230687328862312015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P06LogY ^ 2) = (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogY) := pow_two q11EdgeS005G005082P06LogY
  have hBridge8 : (q11EdgeS005G005082P06LogY ^ 2) = N3.frac (119056923904934677784329) (3437230687328862312015625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P06LogH2 = N3.frac (5771567653370394734226264517655014458898027274075083822587742552546202692832) (28142279763806244587831103378864767453924027068837224011707789752960205078125) := by simp only [q11EdgeS005G005082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P06LogH3 = N3.frac (1202044332368426958806440157656911646796373529505183) (8187486474955263558683763093092477517836419189453125) := by simp only [q11EdgeS005G005082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3437230687328862312015625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8187486474955263558683763093092477517836419189453125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (28142279763806244587831103378864767453924027068837224011707789752960205078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (119056923904934677784329 : Int) * (1202044332368426958806440157656911646796373529505183 : Int) * (28142279763806244587831103378864767453924027068837224011707789752960205078125 : Int) = (143111700609145816660043841882060968113221860307639020246184601954161677207 : Int) * 3437230687328862312015625 * 8187486474955263558683763093092477517836419189453125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P06LogY ^ 2) * q11EdgeS005G005082P06LogH3) = N3.frac (143111700609145816660043841882060968113221860307639020246184601954161677207) (28142279763806244587831103378864767453924027068837224011707789752960205078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (28142279763806244587831103378864767453924027068837224011707789752960205078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (28142279763806244587831103378864767453924027068837224011707789752960205078125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 28142279763806244587831103378864767453924027068837224011707789752960205078125 + (143111700609145816660043841882060968113221860307639020246184601954161677207 : Int) * 5) * (28142279763806244587831103378864767453924027068837224011707789752960205078125 : Int) = (5771567653370394734226264517655014458898027274075083822587742552546202692832 : Int) * 5 * 28142279763806244587831103378864767453924027068837224011707789752960205078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G005082P06LogY ^ 2) * q11EdgeS005G005082P06LogH3)) = N3.frac (5771567653370394734226264517655014458898027274075083822587742552546202692832) (28142279763806244587831103378864767453924027068837224011707789752960205078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28142279763806244587831103378864767453924027068837224011707789752960205078125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (28142279763806244587831103378864767453924027068837224011707789752960205078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5771567653370394734226264517655014458898027274075083822587742552546202692832 : Int) * 28142279763806244587831103378864767453924027068837224011707789752960205078125 = (5771567653370394734226264517655014458898027274075083822587742552546202692832 : Int) * 28142279763806244587831103378864767453924027068837224011707789752960205078125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G005082P06LogY ^ 2) * q11EdgeS005G005082P06LogH3)) = q11EdgeS005G005082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P06LogY ^ 2) 2 3 q11EdgeS005G005082P06LogH3 q11EdgeS005G005082P06LogH2 q11EdgeS005G005082P06LogH3_exact hBridge32
theorem q11EdgeS005G005082P06LogH1_exact : hsum (q11EdgeS005G005082P06LogY ^ 2) 1 5 = q11EdgeS005G005082P06LogH1 := by
  have hBridge1 : q11EdgeS005G005082P06LogY = N3.frac (-345046263427) (1853976992125) := by simp only [q11EdgeS005G005082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1853976992125 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1853976992125 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3437230687328862312015625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-345046263427 : Int) * (-345046263427 : Int) * (3437230687328862312015625 : Int) = (119056923904934677784329 : Int) * 1853976992125 * 1853976992125 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogY) = N3.frac (119056923904934677784329) (3437230687328862312015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P06LogY ^ 2) = (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogY) := pow_two q11EdgeS005G005082P06LogY
  have hBridge8 : (q11EdgeS005G005082P06LogY ^ 2) = N3.frac (119056923904934677784329) (3437230687328862312015625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P06LogH1 = N3.frac (32930980962769125160411107159904133124737183813736026002490137738718946043742139906763577190245464103) (96731507615548871008036593943404462210115864758160538786611217778921686416095818522751331329345703125) := by simp only [q11EdgeS005G005082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P06LogH2 = N3.frac (5771567653370394734226264517655014458898027274075083822587742552546202692832) (28142279763806244587831103378864767453924027068837224011707789752960205078125) := by simp only [q11EdgeS005G005082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3437230687328862312015625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (28142279763806244587831103378864767453924027068837224011707789752960205078125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (96731507615548871008036593943404462210115864758160538786611217778921686416095818522751331329345703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (119056923904934677784329 : Int) * (5771567653370394734226264517655014458898027274075083822587742552546202692832 : Int) * (96731507615548871008036593943404462210115864758160538786611217778921686416095818522751331329345703125 : Int) = (687145090919501491065575845435979054698562227682513073619731812411717238376867065846466747130229728 : Int) * 3437230687328862312015625 * 28142279763806244587831103378864767453924027068837224011707789752960205078125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P06LogY ^ 2) * q11EdgeS005G005082P06LogH2) = N3.frac (687145090919501491065575845435979054698562227682513073619731812411717238376867065846466747130229728) (96731507615548871008036593943404462210115864758160538786611217778921686416095818522751331329345703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (96731507615548871008036593943404462210115864758160538786611217778921686416095818522751331329345703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (96731507615548871008036593943404462210115864758160538786611217778921686416095818522751331329345703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 96731507615548871008036593943404462210115864758160538786611217778921686416095818522751331329345703125 + (687145090919501491065575845435979054698562227682513073619731812411717238376867065846466747130229728 : Int) * 3) * (96731507615548871008036593943404462210115864758160538786611217778921686416095818522751331329345703125 : Int) = (32930980962769125160411107159904133124737183813736026002490137738718946043742139906763577190245464103 : Int) * 3 * 96731507615548871008036593943404462210115864758160538786611217778921686416095818522751331329345703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G005082P06LogY ^ 2) * q11EdgeS005G005082P06LogH2)) = N3.frac (32930980962769125160411107159904133124737183813736026002490137738718946043742139906763577190245464103) (96731507615548871008036593943404462210115864758160538786611217778921686416095818522751331329345703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96731507615548871008036593943404462210115864758160538786611217778921686416095818522751331329345703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (96731507615548871008036593943404462210115864758160538786611217778921686416095818522751331329345703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (32930980962769125160411107159904133124737183813736026002490137738718946043742139906763577190245464103 : Int) * 96731507615548871008036593943404462210115864758160538786611217778921686416095818522751331329345703125 = (32930980962769125160411107159904133124737183813736026002490137738718946043742139906763577190245464103 : Int) * 96731507615548871008036593943404462210115864758160538786611217778921686416095818522751331329345703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G005082P06LogY ^ 2) * q11EdgeS005G005082P06LogH2)) = q11EdgeS005G005082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P06LogY ^ 2) 1 4 q11EdgeS005G005082P06LogH2 q11EdgeS005G005082P06LogH1 q11EdgeS005G005082P06LogH2_exact hBridge32
theorem q11EdgeS005G005082P06LogH0_exact : hsum (q11EdgeS005G005082P06LogY ^ 2) 0 6 = q11EdgeS005G005082P06LogH0 := by
  have hBridge1 : q11EdgeS005G005082P06LogY = N3.frac (-345046263427) (1853976992125) := by simp only [q11EdgeS005G005082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1853976992125 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1853976992125 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3437230687328862312015625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-345046263427 : Int) * (-345046263427 : Int) * (3437230687328862312015625 : Int) = (119056923904934677784329 : Int) * 1853976992125 * 1853976992125 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogY) = N3.frac (119056923904934677784329) (3437230687328862312015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P06LogY ^ 2) = (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogY) := pow_two q11EdgeS005G005082P06LogY
  have hBridge8 : (q11EdgeS005G005082P06LogY ^ 2) = N3.frac (119056923904934677784329) (3437230687328862312015625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P06LogH0 = N3.frac (336409167702349381263900221500052193413389754162560574748144174161815333668199278755396491826609226261067899215785585956770012) (332488506407750125016234442996413794735675852546192265384074878527526500461648089098315799958507478999306447803974151611328125) := by simp only [q11EdgeS005G005082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P06LogH1 = N3.frac (32930980962769125160411107159904133124737183813736026002490137738718946043742139906763577190245464103) (96731507615548871008036593943404462210115864758160538786611217778921686416095818522751331329345703125) := by simp only [q11EdgeS005G005082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3437230687328862312015625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (96731507615548871008036593943404462210115864758160538786611217778921686416095818522751331329345703125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (332488506407750125016234442996413794735675852546192265384074878527526500461648089098315799958507478999306447803974151611328125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (119056923904934677784329 : Int) * (32930980962769125160411107159904133124737183813736026002490137738718946043742139906763577190245464103 : Int) * (332488506407750125016234442996413794735675852546192265384074878527526500461648089098315799958507478999306447803974151611328125 : Int) = (3920661294599256247665778503638398677713901616368309364069295634288833206551189657080691868101747261761451411811434345441887 : Int) * 3437230687328862312015625 * 96731507615548871008036593943404462210115864758160538786611217778921686416095818522751331329345703125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P06LogY ^ 2) * q11EdgeS005G005082P06LogH1) = N3.frac (3920661294599256247665778503638398677713901616368309364069295634288833206551189657080691868101747261761451411811434345441887) (332488506407750125016234442996413794735675852546192265384074878527526500461648089098315799958507478999306447803974151611328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (332488506407750125016234442996413794735675852546192265384074878527526500461648089098315799958507478999306447803974151611328125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (332488506407750125016234442996413794735675852546192265384074878527526500461648089098315799958507478999306447803974151611328125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 332488506407750125016234442996413794735675852546192265384074878527526500461648089098315799958507478999306447803974151611328125 + (3920661294599256247665778503638398677713901616368309364069295634288833206551189657080691868101747261761451411811434345441887 : Int) * 1) * (332488506407750125016234442996413794735675852546192265384074878527526500461648089098315799958507478999306447803974151611328125 : Int) = (336409167702349381263900221500052193413389754162560574748144174161815333668199278755396491826609226261067899215785585956770012 : Int) * 1 * 332488506407750125016234442996413794735675852546192265384074878527526500461648089098315799958507478999306447803974151611328125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G005082P06LogY ^ 2) * q11EdgeS005G005082P06LogH1)) = N3.frac (336409167702349381263900221500052193413389754162560574748144174161815333668199278755396491826609226261067899215785585956770012) (332488506407750125016234442996413794735675852546192265384074878527526500461648089098315799958507478999306447803974151611328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (332488506407750125016234442996413794735675852546192265384074878527526500461648089098315799958507478999306447803974151611328125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (332488506407750125016234442996413794735675852546192265384074878527526500461648089098315799958507478999306447803974151611328125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (336409167702349381263900221500052193413389754162560574748144174161815333668199278755396491826609226261067899215785585956770012 : Int) * 332488506407750125016234442996413794735675852546192265384074878527526500461648089098315799958507478999306447803974151611328125 = (336409167702349381263900221500052193413389754162560574748144174161815333668199278755396491826609226261067899215785585956770012 : Int) * 332488506407750125016234442996413794735675852546192265384074878527526500461648089098315799958507478999306447803974151611328125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G005082P06LogY ^ 2) * q11EdgeS005G005082P06LogH1)) = q11EdgeS005G005082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P06LogY ^ 2) 0 5 q11EdgeS005G005082P06LogH1 q11EdgeS005G005082P06LogH0 q11EdgeS005G005082P06LogH1_exact hBridge32
theorem q11EdgeS005G005082P06LogP0_exact : (q11EdgeS005G005082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G005082P06LogP0 := by
  have hBridge1 : q11EdgeS005G005082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G005082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G005082P06LogP1_exact : (q11EdgeS005G005082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G005082P06LogP1 := by
  have hBridge1 : q11EdgeS005G005082P06LogP1 = N3.frac (119056923904934677784329) (3437230687328862312015625) := by simp only [q11EdgeS005G005082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P06LogY = N3.frac (-345046263427) (1853976992125) := by simp only [q11EdgeS005G005082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1853976992125 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1853976992125 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3437230687328862312015625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-345046263427 : Int) * (-345046263427 : Int) * (3437230687328862312015625 : Int) = (119056923904934677784329 : Int) * 1853976992125 * 1853976992125 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogY) = N3.frac (119056923904934677784329) (3437230687328862312015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P06LogY ^ 2) = (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogY) := pow_two q11EdgeS005G005082P06LogY
  have hBridge10 : (q11EdgeS005G005082P06LogY ^ 2) = N3.frac (119056923904934677784329) (3437230687328862312015625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3437230687328862312015625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3437230687328862312015625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (119056923904934677784329 : Int) * (3437230687328862312015625 : Int) = (119056923904934677784329 : Int) * 1 * 3437230687328862312015625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P06LogP0 * (q11EdgeS005G005082P06LogY ^ 2)) = N3.frac (119056923904934677784329) (3437230687328862312015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3437230687328862312015625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3437230687328862312015625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (119056923904934677784329 : Int) * 3437230687328862312015625 = (119056923904934677784329 : Int) * 3437230687328862312015625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P06LogP0 * (q11EdgeS005G005082P06LogY ^ 2)) = q11EdgeS005G005082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P06LogY ^ 2) 0 q11EdgeS005G005082P06LogP0 q11EdgeS005G005082P06LogP1 q11EdgeS005G005082P06LogP0_exact hBridge19
theorem q11EdgeS005G005082P06LogP2_exact : (q11EdgeS005G005082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G005082P06LogP2 := by
  have hBridge1 : q11EdgeS005G005082P06LogP2 = N3.frac (14174551129705406324904107775961350168637980241) (11814554797915243230423900567233012291250244140625) := by simp only [q11EdgeS005G005082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P06LogP1 = N3.frac (119056923904934677784329) (3437230687328862312015625) := by simp only [q11EdgeS005G005082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P06LogY = N3.frac (-345046263427) (1853976992125) := by simp only [q11EdgeS005G005082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1853976992125 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1853976992125 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3437230687328862312015625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-345046263427 : Int) * (-345046263427 : Int) * (3437230687328862312015625 : Int) = (119056923904934677784329 : Int) * 1853976992125 * 1853976992125 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogY) = N3.frac (119056923904934677784329) (3437230687328862312015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P06LogY ^ 2) = (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogY) := pow_two q11EdgeS005G005082P06LogY
  have hBridge10 : (q11EdgeS005G005082P06LogY ^ 2) = N3.frac (119056923904934677784329) (3437230687328862312015625) := hBridge9.trans hBridge8
  have hInt11 : (3437230687328862312015625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3437230687328862312015625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11814554797915243230423900567233012291250244140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (119056923904934677784329 : Int) * (119056923904934677784329 : Int) * (11814554797915243230423900567233012291250244140625 : Int) = (14174551129705406324904107775961350168637980241 : Int) * 3437230687328862312015625 * 3437230687328862312015625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P06LogP1 * (q11EdgeS005G005082P06LogY ^ 2)) = N3.frac (14174551129705406324904107775961350168637980241) (11814554797915243230423900567233012291250244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11814554797915243230423900567233012291250244140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11814554797915243230423900567233012291250244140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14174551129705406324904107775961350168637980241 : Int) * 11814554797915243230423900567233012291250244140625 = (14174551129705406324904107775961350168637980241 : Int) * 11814554797915243230423900567233012291250244140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P06LogP1 * (q11EdgeS005G005082P06LogY ^ 2)) = q11EdgeS005G005082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P06LogY ^ 2) 1 q11EdgeS005G005082P06LogP1 q11EdgeS005G005082P06LogP2 q11EdgeS005G005082P06LogP1_exact hBridge19
theorem q11EdgeS005G005082P06LogP3_exact : (q11EdgeS005G005082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G005082P06LogP3 := by
  have hBridge1 : q11EdgeS005G005082P06LogP3 = N3.frac (1687578455235942432805279832657899181622055755580554438739375561443289) (40609350308522719462959745135446994883007254067586181835076175689697265625) := by simp only [q11EdgeS005G005082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P06LogP2 = N3.frac (14174551129705406324904107775961350168637980241) (11814554797915243230423900567233012291250244140625) := by simp only [q11EdgeS005G005082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P06LogY = N3.frac (-345046263427) (1853976992125) := by simp only [q11EdgeS005G005082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1853976992125 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1853976992125 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3437230687328862312015625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-345046263427 : Int) * (-345046263427 : Int) * (3437230687328862312015625 : Int) = (119056923904934677784329 : Int) * 1853976992125 * 1853976992125 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogY) = N3.frac (119056923904934677784329) (3437230687328862312015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P06LogY ^ 2) = (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogY) := pow_two q11EdgeS005G005082P06LogY
  have hBridge10 : (q11EdgeS005G005082P06LogY ^ 2) = N3.frac (119056923904934677784329) (3437230687328862312015625) := hBridge9.trans hBridge8
  have hInt11 : (11814554797915243230423900567233012291250244140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3437230687328862312015625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (40609350308522719462959745135446994883007254067586181835076175689697265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14174551129705406324904107775961350168637980241 : Int) * (119056923904934677784329 : Int) * (40609350308522719462959745135446994883007254067586181835076175689697265625 : Int) = (1687578455235942432805279832657899181622055755580554438739375561443289 : Int) * 11814554797915243230423900567233012291250244140625 * 3437230687328862312015625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P06LogP2 * (q11EdgeS005G005082P06LogY ^ 2)) = N3.frac (1687578455235942432805279832657899181622055755580554438739375561443289) (40609350308522719462959745135446994883007254067586181835076175689697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40609350308522719462959745135446994883007254067586181835076175689697265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (40609350308522719462959745135446994883007254067586181835076175689697265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1687578455235942432805279832657899181622055755580554438739375561443289 : Int) * 40609350308522719462959745135446994883007254067586181835076175689697265625 = (1687578455235942432805279832657899181622055755580554438739375561443289 : Int) * 40609350308522719462959745135446994883007254067586181835076175689697265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P06LogP2 * (q11EdgeS005G005082P06LogY ^ 2)) = q11EdgeS005G005082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P06LogY ^ 2) 2 q11EdgeS005G005082P06LogP2 q11EdgeS005G005082P06LogP3 q11EdgeS005G005082P06LogP2_exact hBridge19
theorem q11EdgeS005G005082P06LogP4_exact : (q11EdgeS005G005082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G005082P06LogP4 := by
  have hBridge1 : q11EdgeS005G005082P06LogP4 = N3.frac (200917899728632810679644121468195989848762480482317658585027400507109220598139079763906418081) (139583705072942093806690611750944389913587106433132090601170588425572419070845336973667144775390625) := by simp only [q11EdgeS005G005082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P06LogP3 = N3.frac (1687578455235942432805279832657899181622055755580554438739375561443289) (40609350308522719462959745135446994883007254067586181835076175689697265625) := by simp only [q11EdgeS005G005082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P06LogY = N3.frac (-345046263427) (1853976992125) := by simp only [q11EdgeS005G005082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1853976992125 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1853976992125 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3437230687328862312015625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-345046263427 : Int) * (-345046263427 : Int) * (3437230687328862312015625 : Int) = (119056923904934677784329 : Int) * 1853976992125 * 1853976992125 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogY) = N3.frac (119056923904934677784329) (3437230687328862312015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P06LogY ^ 2) = (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogY) := pow_two q11EdgeS005G005082P06LogY
  have hBridge10 : (q11EdgeS005G005082P06LogY ^ 2) = N3.frac (119056923904934677784329) (3437230687328862312015625) := hBridge9.trans hBridge8
  have hInt11 : (40609350308522719462959745135446994883007254067586181835076175689697265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3437230687328862312015625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (139583705072942093806690611750944389913587106433132090601170588425572419070845336973667144775390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1687578455235942432805279832657899181622055755580554438739375561443289 : Int) * (119056923904934677784329 : Int) * (139583705072942093806690611750944389913587106433132090601170588425572419070845336973667144775390625 : Int) = (200917899728632810679644121468195989848762480482317658585027400507109220598139079763906418081 : Int) * 40609350308522719462959745135446994883007254067586181835076175689697265625 * 3437230687328862312015625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P06LogP3 * (q11EdgeS005G005082P06LogY ^ 2)) = N3.frac (200917899728632810679644121468195989848762480482317658585027400507109220598139079763906418081) (139583705072942093806690611750944389913587106433132090601170588425572419070845336973667144775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (139583705072942093806690611750944389913587106433132090601170588425572419070845336973667144775390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (139583705072942093806690611750944389913587106433132090601170588425572419070845336973667144775390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (200917899728632810679644121468195989848762480482317658585027400507109220598139079763906418081 : Int) * 139583705072942093806690611750944389913587106433132090601170588425572419070845336973667144775390625 = (200917899728632810679644121468195989848762480482317658585027400507109220598139079763906418081 : Int) * 139583705072942093806690611750944389913587106433132090601170588425572419070845336973667144775390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P06LogP3 * (q11EdgeS005G005082P06LogY ^ 2)) = q11EdgeS005G005082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P06LogY ^ 2) 3 q11EdgeS005G005082P06LogP3 q11EdgeS005G005082P06LogP4 q11EdgeS005G005082P06LogP3_exact hBridge19
theorem q11EdgeS005G005082P06LogP5_exact : (q11EdgeS005G005082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G005082P06LogP5 := by
  have hBridge1 : q11EdgeS005G005082P06LogP5 = N3.frac (23920667099131132288394423397286404215658194277586142986772858312318837983729133120781467426421141759501651824052649) (479781394527777958176384477628302734106314361538516977466197515912736652902811095379965079305205597401596605777740478515625) := by simp only [q11EdgeS005G005082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P06LogP4 = N3.frac (200917899728632810679644121468195989848762480482317658585027400507109220598139079763906418081) (139583705072942093806690611750944389913587106433132090601170588425572419070845336973667144775390625) := by simp only [q11EdgeS005G005082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P06LogY = N3.frac (-345046263427) (1853976992125) := by simp only [q11EdgeS005G005082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1853976992125 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1853976992125 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3437230687328862312015625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-345046263427 : Int) * (-345046263427 : Int) * (3437230687328862312015625 : Int) = (119056923904934677784329 : Int) * 1853976992125 * 1853976992125 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogY) = N3.frac (119056923904934677784329) (3437230687328862312015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P06LogY ^ 2) = (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogY) := pow_two q11EdgeS005G005082P06LogY
  have hBridge10 : (q11EdgeS005G005082P06LogY ^ 2) = N3.frac (119056923904934677784329) (3437230687328862312015625) := hBridge9.trans hBridge8
  have hInt11 : (139583705072942093806690611750944389913587106433132090601170588425572419070845336973667144775390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3437230687328862312015625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (479781394527777958176384477628302734106314361538516977466197515912736652902811095379965079305205597401596605777740478515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (200917899728632810679644121468195989848762480482317658585027400507109220598139079763906418081 : Int) * (119056923904934677784329 : Int) * (479781394527777958176384477628302734106314361538516977466197515912736652902811095379965079305205597401596605777740478515625 : Int) = (23920667099131132288394423397286404215658194277586142986772858312318837983729133120781467426421141759501651824052649 : Int) * 139583705072942093806690611750944389913587106433132090601170588425572419070845336973667144775390625 * 3437230687328862312015625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P06LogP4 * (q11EdgeS005G005082P06LogY ^ 2)) = N3.frac (23920667099131132288394423397286404215658194277586142986772858312318837983729133120781467426421141759501651824052649) (479781394527777958176384477628302734106314361538516977466197515912736652902811095379965079305205597401596605777740478515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (479781394527777958176384477628302734106314361538516977466197515912736652902811095379965079305205597401596605777740478515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (479781394527777958176384477628302734106314361538516977466197515912736652902811095379965079305205597401596605777740478515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (23920667099131132288394423397286404215658194277586142986772858312318837983729133120781467426421141759501651824052649 : Int) * 479781394527777958176384477628302734106314361538516977466197515912736652902811095379965079305205597401596605777740478515625 = (23920667099131132288394423397286404215658194277586142986772858312318837983729133120781467426421141759501651824052649 : Int) * 479781394527777958176384477628302734106314361538516977466197515912736652902811095379965079305205597401596605777740478515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P06LogP4 * (q11EdgeS005G005082P06LogY ^ 2)) = q11EdgeS005G005082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P06LogY ^ 2) 4 q11EdgeS005G005082P06LogP4 q11EdgeS005G005082P06LogP5 q11EdgeS005G005082P06LogP4_exact hBridge19
theorem q11EdgeS005G005082P06LogP6_exact : (q11EdgeS005G005082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G005082P06LogP6 := by
  have hBridge1 : q11EdgeS005G005082P06LogP6 = N3.frac (2847921042576529757500619743277026077899217614583948564496846713535627597175896613881605080299096504636917428792352449392742827316763137521) (1649119332480314290432557077052488771106487165186069112372073339058254182211838627710996373903755576057820536935265164002790697850286960601806640625) := by simp only [q11EdgeS005G005082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P06LogP5 = N3.frac (23920667099131132288394423397286404215658194277586142986772858312318837983729133120781467426421141759501651824052649) (479781394527777958176384477628302734106314361538516977466197515912736652902811095379965079305205597401596605777740478515625) := by simp only [q11EdgeS005G005082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P06LogY = N3.frac (-345046263427) (1853976992125) := by simp only [q11EdgeS005G005082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1853976992125 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1853976992125 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3437230687328862312015625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-345046263427 : Int) * (-345046263427 : Int) * (3437230687328862312015625 : Int) = (119056923904934677784329 : Int) * 1853976992125 * 1853976992125 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogY) = N3.frac (119056923904934677784329) (3437230687328862312015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P06LogY ^ 2) = (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogY) := pow_two q11EdgeS005G005082P06LogY
  have hBridge10 : (q11EdgeS005G005082P06LogY ^ 2) = N3.frac (119056923904934677784329) (3437230687328862312015625) := hBridge9.trans hBridge8
  have hInt11 : (479781394527777958176384477628302734106314361538516977466197515912736652902811095379965079305205597401596605777740478515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3437230687328862312015625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1649119332480314290432557077052488771106487165186069112372073339058254182211838627710996373903755576057820536935265164002790697850286960601806640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23920667099131132288394423397286404215658194277586142986772858312318837983729133120781467426421141759501651824052649 : Int) * (119056923904934677784329 : Int) * (1649119332480314290432557077052488771106487165186069112372073339058254182211838627710996373903755576057820536935265164002790697850286960601806640625 : Int) = (2847921042576529757500619743277026077899217614583948564496846713535627597175896613881605080299096504636917428792352449392742827316763137521 : Int) * 479781394527777958176384477628302734106314361538516977466197515912736652902811095379965079305205597401596605777740478515625 * 3437230687328862312015625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P06LogP5 * (q11EdgeS005G005082P06LogY ^ 2)) = N3.frac (2847921042576529757500619743277026077899217614583948564496846713535627597175896613881605080299096504636917428792352449392742827316763137521) (1649119332480314290432557077052488771106487165186069112372073339058254182211838627710996373903755576057820536935265164002790697850286960601806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1649119332480314290432557077052488771106487165186069112372073339058254182211838627710996373903755576057820536935265164002790697850286960601806640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1649119332480314290432557077052488771106487165186069112372073339058254182211838627710996373903755576057820536935265164002790697850286960601806640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2847921042576529757500619743277026077899217614583948564496846713535627597175896613881605080299096504636917428792352449392742827316763137521 : Int) * 1649119332480314290432557077052488771106487165186069112372073339058254182211838627710996373903755576057820536935265164002790697850286960601806640625 = (2847921042576529757500619743277026077899217614583948564496846713535627597175896613881605080299096504636917428792352449392742827316763137521 : Int) * 1649119332480314290432557077052488771106487165186069112372073339058254182211838627710996373903755576057820536935265164002790697850286960601806640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P06LogP5 * (q11EdgeS005G005082P06LogY ^ 2)) = q11EdgeS005G005082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P06LogY ^ 2) 5 q11EdgeS005G005082P06LogP5 q11EdgeS005G005082P06LogP6 q11EdgeS005G005082P06LogP5_exact hBridge19
def q11EdgeS005G005082P06LogPositive : QI := ⟨((174017047925 : Rat) / 549755813888), ((348034097317 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G005082P06LogPositive_exact : logPos q11EdgeS005G005082P06LogArgument q11EdgeS005G005082P06LogK = q11EdgeS005G005082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G005082P06LogArgument q11EdgeS005G005082P06LogK q11EdgeS005G005082P06LogDown q11EdgeS005G005082P06LogUp q11EdgeS005G005082P06LogY q11EdgeS005G005082P06LogH0 q11EdgeS005G005082P06LogP6 q11EdgeS005G005082P06LogPositive
    q11EdgeS005G005082P06LogDown_exact q11EdgeS005G005082P06LogUp_exact q11EdgeS005G005082P06LogY_exact q11EdgeS005G005082P06LogH0_exact q11EdgeS005G005082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P06LogDown = N3.frac (754465364349) (1099511627776) := by simp only [q11EdgeS005G005082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082P06LogUp = N3.frac (377232682175) (549755813888) := by simp only [q11EdgeS005G005082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G005082P06LogY = N3.frac (-345046263427) (1853976992125) := by simp only [q11EdgeS005G005082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G005082P06LogH0 = N3.frac (336409167702349381263900221500052193413389754162560574748144174161815333668199278755396491826609226261067899215785585956770012) (332488506407750125016234442996413794735675852546192265384074878527526500461648089098315799958507478999306447803974151611328125) := by simp only [q11EdgeS005G005082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G005082P06LogP6 = N3.frac (2847921042576529757500619743277026077899217614583948564496846713535627597175896613881605080299096504636917428792352449392742827316763137521) (1649119332480314290432557077052488771106487165186069112372073339058254182211838627710996373903755576057820536935265164002790697850286960601806640625) := by simp only [q11EdgeS005G005082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (754465364349 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G005082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1853976992125 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-345046263427 : Int) * 1 < (0 : Int) * 1853976992125 := by decide +kernel
  have hBridge16 : q11EdgeS005G005082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G005082P06LogY) = N3.frac (345046263427) (1853976992125) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-345046263427) (1853976992125))
  have hInt18 : (1853976992125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (332488506407750125016234442996413794735675852546192265384074878527526500461648089098315799958507478999306447803974151611328125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (616426041025974365566191049420316019325905476532584558798706901168238330342113748146749530210436895719450773060730309225618839263916015625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-345046263427 : Int) * (336409167702349381263900221500052193413389754162560574748144174161815333668199278755396491826609226261067899215785585956770012 : Int) * (616426041025974365566191049420316019325905476532584558798706901168238330342113748146749530210436895719450773060730309225618839263916015625 : Int) = (-116076726298282664934374174033150658222765635423797645855392678897213100545405390550165942616635859492665080627143440008789217394605951124 : Int) * 1853976992125 * 332488506407750125016234442996413794735675852546192265384074878527526500461648089098315799958507478999306447803974151611328125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogH0) = N3.frac (-116076726298282664934374174033150658222765635423797645855392678897213100545405390550165942616635859492665080627143440008789217394605951124) (616426041025974365566191049420316019325905476532584558798706901168238330342113748146749530210436895719450773060730309225618839263916015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (616426041025974365566191049420316019325905476532584558798706901168238330342113748146749530210436895719450773060730309225618839263916015625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (616426041025974365566191049420316019325905476532584558798706901168238330342113748146749530210436895719450773060730309225618839263916015625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-116076726298282664934374174033150658222765635423797645855392678897213100545405390550165942616635859492665080627143440008789217394605951124 : Int) * (616426041025974365566191049420316019325905476532584558798706901168238330342113748146749530210436895719450773060730309225618839263916015625 : Int) = (-232153452596565329868748348066301316445531270847595291710785357794426201090810781100331885233271718985330161254286880017578434789211902248 : Int) * 1 * 616426041025974365566191049420316019325905476532584558798706901168238330342113748146749530210436895719450773060730309225618839263916015625 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogH0)) = N3.frac (-232153452596565329868748348066301316445531270847595291710785357794426201090810781100331885233271718985330161254286880017578434789211902248) (616426041025974365566191049420316019325905476532584558798706901168238330342113748146749530210436895719450773060730309225618839263916015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1853976992125 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1649119332480314290432557077052488771106487165186069112372073339058254182211838627710996373903755576057820536935265164002790697850286960601806640625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3057429299687040903950805834886154992601342682586586428907945152997127368890806258569520731076866607140874784150295374597188723106404722784645855426788330078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (345046263427 : Int) * (2847921042576529757500619743277026077899217614583948564496846713535627597175896613881605080299096504636917428792352449392742827316763137521 : Int) * (3057429299687040903950805834886154992601342682586586428907945152997127368890806258569520731076866607140874784150295374597188723106404722784645855426788330078125 : Int) = (982664514276157769514063269054521852311962063798931673391197470829453366444925464288309611526463540489044738124333557736197027776404625122033993744467 : Int) * 1853976992125 * 1649119332480314290432557077052488771106487165186069112372073339058254182211838627710996373903755576057820536935265164002790697850286960601806640625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G005082P06LogY) * q11EdgeS005G005082P06LogP6) = N3.frac (982664514276157769514063269054521852311962063798931673391197470829453366444925464288309611526463540489044738124333557736197027776404625122033993744467) (3057429299687040903950805834886154992601342682586586428907945152997127368890806258569520731076866607140874784150295374597188723106404722784645855426788330078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1853976992125 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1853976992125 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3437230687328862312015625 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-345046263427 : Int) * (-345046263427 : Int) * (3437230687328862312015625 : Int) = (119056923904934677784329 : Int) * 1853976992125 * 1853976992125 := by decide +kernel
  have hBridge37 : (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogY) = N3.frac (119056923904934677784329) (3437230687328862312015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G005082P06LogY ^ 2) = (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogY) := pow_two q11EdgeS005G005082P06LogY
  have hBridge39 : (q11EdgeS005G005082P06LogY ^ 2) = N3.frac (119056923904934677784329) (3437230687328862312015625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3437230687328862312015625 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3437230687328862312015625 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3437230687328862312015625 - (119056923904934677784329 : Int) * 1) * (3437230687328862312015625 : Int) = (3318173763423927634231296 : Int) * 1 * 3437230687328862312015625 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G005082P06LogY ^ 2)) = N3.frac (3318173763423927634231296) (3437230687328862312015625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3057429299687040903950805834886154992601342682586586428907945152997127368890806258569520731076866607140874784150295374597188723106404722784645855426788330078125 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3437230687328862312015625 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (2951527729327084811808096541062336483876695331919603311926270947763395171220429258015563794433449539347072407775450539576850944000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3318173763423927634231296 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (982664514276157769514063269054521852311962063798931673391197470829453366444925464288309611526463540489044738124333557736197027776404625122033993744467 : Int) * 3437230687328862312015625 * (2951527729327084811808096541062336483876695331919603311926270947763395171220429258015563794433449539347072407775450539576850944000000000000000000000000000000000 : Int) = (982664514276157769514063269054521852311962063798931673391197470829453366444925464288309611526463540489044738124333557736197027776404625122033993744467 : Int) * 3057429299687040903950805834886154992601342682586586428907945152997127368890806258569520731076866607140874784150295374597188723106404722784645855426788330078125 * (3318173763423927634231296 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G005082P06LogY) * q11EdgeS005G005082P06LogP6) / ((1 : Rat) - (q11EdgeS005G005082P06LogY ^ 2))) = N3.frac (982664514276157769514063269054521852311962063798931673391197470829453366444925464288309611526463540489044738124333557736197027776404625122033993744467) (2951527729327084811808096541062336483876695331919603311926270947763395171220429258015563794433449539347072407775450539576850944000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2951527729327084811808096541062336483876695331919603311926270947763395171220429258015563794433449539347072407775450539576850944000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1475763864663542405904048270531168241938347665959801655963135473881697585610214629007781897216724769673536203887725269788425472000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (982664514276157769514063269054521852311962063798931673391197470829453366444925464288309611526463540489044738124333557736197027776404625122033993744467 : Int) * (1475763864663542405904048270531168241938347665959801655963135473881697585610214629007781897216724769673536203887725269788425472000000000000000000000000000000000 : Int) = (982664514276157769514063269054521852311962063798931673391197470829453366444925464288309611526463540489044738124333557736197027776404625122033993744467 : Int) * 1 * 2951527729327084811808096541062336483876695331919603311926270947763395171220429258015563794433449539347072407775450539576850944000000000000000000000000000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G005082P06LogY) * q11EdgeS005G005082P06LogP6) / ((1 : Rat) - (q11EdgeS005G005082P06LogY ^ 2)))) = N3.frac (982664514276157769514063269054521852311962063798931673391197470829453366444925464288309611526463540489044738124333557736197027776404625122033993744467) (1475763864663542405904048270531168241938347665959801655963135473881697585610214629007781897216724769673536203887725269788425472000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G005082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G005082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G005082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G005082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((377232682175 : Int) * 1099511627776 - (754465364349 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G005082P06LogUp - q11EdgeS005G005082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (754465364349 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (754465364349 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (754465364349 : Int) = (1 : Int) * 1099511627776 * (754465364349 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G005082P06LogUp - q11EdgeS005G005082P06LogDown) / q11EdgeS005G005082P06LogDown) = N3.frac (1) (754465364349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (616426041025974365566191049420316019325905476532584558798706901168238330342113748146749530210436895719450773060730309225618839263916015625 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1475763864663542405904048270531168241938347665959801655963135473881697585610214629007781897216724769673536203887725269788425472000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (68180290547455659152767030098539972777551662167342836505496858893334428455191915860159523651412684358917372619612907464225256806400000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-232153452596565329868748348066301316445531270847595291710785357794426201090810781100331885233271718985330161254286880017578434789211902248 : Int) * 1475763864663542405904048270531168241938347665959801655963135473881697585610214629007781897216724769673536203887725269788425472000000000000000000000000000000000 - (982664514276157769514063269054521852311962063798931673391197470829453366444925464288309611526463540489044738124333557736197027776404625122033993744467 : Int) * 616426041025974365566191049420316019325905476532584558798706901168238330342113748146749530210436895719450773060730309225618839263916015625) * (68180290547455659152767030098539972777551662167342836505496858893334428455191915860159523651412684358917372619612907464225256806400000000000000000000000000000000 : Int) = (-25677516561872552740352164417971589862198905965103315994479950170156357075736168268992648728600741910326425723994287169119442883836796415163028058025953090139489 : Int) * 616426041025974365566191049420316019325905476532584558798706901168238330342113748146749530210436895719450773060730309225618839263916015625 * 1475763864663542405904048270531168241938347665959801655963135473881697585610214629007781897216724769673536203887725269788425472000000000000000000000000000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082P06LogY) * q11EdgeS005G005082P06LogP6) / ((1 : Rat) - (q11EdgeS005G005082P06LogY ^ 2))))) = N3.frac (-25677516561872552740352164417971589862198905965103315994479950170156357075736168268992648728600741910326425723994287169119442883836796415163028058025953090139489) (68180290547455659152767030098539972777551662167342836505496858893334428455191915860159523651412684358917372619612907464225256806400000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G005082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (68180290547455659152767030098539972777551662167342836505496858893334428455191915860159523651412684358917372619612907464225256806400000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (68180290547455659152767030098539972777551662167342836505496858893334428455191915860159523651412684358917372619612907464225256806400000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-25677516561872552740352164417971589862198905965103315994479950170156357075736168268992648728600741910326425723994287169119442883836796415163028058025953090139489 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 68180290547455659152767030098539972777551662167342836505496858893334428455191915860159523651412684358917372619612907464225256806400000000000000000000000000000000) * (68180290547455659152767030098539972777551662167342836505496858893334428455191915860159523651412684358917372619612907464225256806400000000000000000000000000000000 : Int) = (21581459600854227463165511078190337126080913027371981606501689490405204479241599308475486086953317443256864152812156825935078069117769817482905207842846909860511 : Int) * 68180290547455659152767030098539972777551662167342836505496858893334428455191915860159523651412684358917372619612907464225256806400000000000000000000000000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082P06LogY) * q11EdgeS005G005082P06LogP6) / ((1 : Rat) - (q11EdgeS005G005082P06LogY ^ 2))))) + ((q11EdgeS005G005082P06LogK : Rat) * L2.lo)) = N3.frac (21581459600854227463165511078190337126080913027371981606501689490405204479241599308475486086953317443256864152812156825935078069117769817482905207842846909860511) (68180290547455659152767030098539972777551662167342836505496858893334428455191915860159523651412684358917372619612907464225256806400000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (616426041025974365566191049420316019325905476532584558798706901168238330342113748146749530210436895719450773060730309225618839263916015625 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1475763864663542405904048270531168241938347665959801655963135473881697585610214629007781897216724769673536203887725269788425472000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (340901452737278295763835150492699863887758310836714182527484294466672142275959579300797618257063421794586863098064537321126284032000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-232153452596565329868748348066301316445531270847595291710785357794426201090810781100331885233271718985330161254286880017578434789211902248 : Int) * 1475763864663542405904048270531168241938347665959801655963135473881697585610214629007781897216724769673536203887725269788425472000000000000000000000000000000000 + (982664514276157769514063269054521852311962063798931673391197470829453366444925464288309611526463540489044738124333557736197027776404625122033993744467 : Int) * 616426041025974365566191049420316019325905476532584558798706901168238330342113748146749530210436895719450773060730309225618839263916015625) * (340901452737278295763835150492699863887758310836714182527484294466672142275959579300797618257063421794586863098064537321126284032000000000000000000000000000000000 : Int) = (-128387582355371758106175932574360719007805434057390106497293317744048553855473386047407679141804669026405972914032766832155110745060955243116203483750060340753691 : Int) * 616426041025974365566191049420316019325905476532584558798706901168238330342113748146749530210436895719450773060730309225618839263916015625 * 1475763864663542405904048270531168241938347665959801655963135473881697585610214629007781897216724769673536203887725269788425472000000000000000000000000000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082P06LogY) * q11EdgeS005G005082P06LogP6) / ((1 : Rat) - (q11EdgeS005G005082P06LogY ^ 2))))) = N3.frac (-128387582355371758106175932574360719007805434057390106497293317744048553855473386047407679141804669026405972914032766832155110745060955243116203483750060340753691) (340901452737278295763835150492699863887758310836714182527484294466672142275959579300797618257063421794586863098064537321126284032000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (340901452737278295763835150492699863887758310836714182527484294466672142275959579300797618257063421794586863098064537321126284032000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (754465364349 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (340901452737278295763835150492699863887758310836714182527484294466672142275959579300797618257063421794586863098064537321126284032000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-128387582355371758106175932574360719007805434057390106497293317744048553855473386047407679141804669026405972914032766832155110745060955243116203483750060340753691 : Int) * 754465364349 + (1 : Int) * 340901452737278295763835150492699863887758310836714182527484294466672142275959579300797618257063421794586863098064537321126284032000000000000000000000000000000000) * (340901452737278295763835150492699863887758310836714182527484294466672142275959579300797618257063421794586863098064537321126284032000000000000000000000000000000000 : Int) = (-128387582354919913039661276286507297938058545172314536494128347733015801183455109725657829876345081640215945741341685708079973977060955243116203483750060340753691 : Int) * 340901452737278295763835150492699863887758310836714182527484294466672142275959579300797618257063421794586863098064537321126284032000000000000000000000000000000000 * 754465364349 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082P06LogY) * q11EdgeS005G005082P06LogP6) / ((1 : Rat) - (q11EdgeS005G005082P06LogY ^ 2))))) + ((q11EdgeS005G005082P06LogUp - q11EdgeS005G005082P06LogDown) / q11EdgeS005G005082P06LogDown)) = N3.frac (-128387582354919913039661276286507297938058545172314536494128347733015801183455109725657829876345081640215945741341685708079973977060955243116203483750060340753691) (340901452737278295763835150492699863887758310836714182527484294466672142275959579300797618257063421794586863098064537321126284032000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G005082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (340901452737278295763835150492699863887758310836714182527484294466672142275959579300797618257063421794586863098064537321126284032000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (340901452737278295763835150492699863887758310836714182527484294466672142275959579300797618257063421794586863098064537321126284032000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-128387582354919913039661276286507297938058545172314536494128347733015801183455109725657829876345081640215945741341685708079973977060955243116203483750060340753691 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 340901452737278295763835150492699863887758310836714182527484294466672142275959579300797618257063421794586863098064537321126284032000000000000000000000000000000000) * (340901452737278295763835150492699863887758310836714182527484294466672142275959579300797618257063421794586863098064537321126284032000000000000000000000000000000000 : Int) = (107907298458713987978268002647039615299104384940554651374667608880628720773961212456149516343701174707001301260947597688987217650809940457434589129625939659246309 : Int) * 340901452737278295763835150492699863887758310836714182527484294466672142275959579300797618257063421794586863098064537321126284032000000000000000000000000000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082P06LogY) * q11EdgeS005G005082P06LogP6) / ((1 : Rat) - (q11EdgeS005G005082P06LogY ^ 2))))) + ((q11EdgeS005G005082P06LogUp - q11EdgeS005G005082P06LogDown) / q11EdgeS005G005082P06LogDown)) + ((q11EdgeS005G005082P06LogK : Rat) * L2.hi)) = N3.frac (107907298458713987978268002647039615299104384940554651374667608880628720773961212456149516343701174707001301260947597688987217650809940457434589129625939659246309) (340901452737278295763835150492699863887758310836714182527484294466672142275959579300797618257063421794586863098064537321126284032000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (68180290547455659152767030098539972777551662167342836505496858893334428455191915860159523651412684358917372619612907464225256806400000000000000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (348034095850 : Int) * 68180290547455659152767030098539972777551662167342836505496858893334428455191915860159523651412684358917372619612907464225256806400000000000000000000000000000000 ≤ (21581459600854227463165511078190337126080913027371981606501689490405204479241599308475486086953317443256864152812156825935078069117769817482905207842846909860511 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (21581459600854227463165511078190337126080913027371981606501689490405204479241599308475486086953317443256864152812156825935078069117769817482905207842846909860511 : Int) * 1099511627776 < ((348034095850 : Int)+1) * 68180290547455659152767030098539972777551662167342836505496858893334428455191915860159523651412684358917372619612907464225256806400000000000000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082P06LogY) * q11EdgeS005G005082P06LogP6) / ((1 : Rat) - (q11EdgeS005G005082P06LogY ^ 2))))) + ((q11EdgeS005G005082P06LogK : Rat) * L2.lo))) = N3.frac (348034095850) 1099511627776 := root129_rdn_cert (348034095850 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (340901452737278295763835150492699863887758310836714182527484294466672142275959579300797618257063421794586863098064537321126284032000000000000000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((348034097317 : Int)-1) * 340901452737278295763835150492699863887758310836714182527484294466672142275959579300797618257063421794586863098064537321126284032000000000000000000000000000000000 < (107907298458713987978268002647039615299104384940554651374667608880628720773961212456149516343701174707001301260947597688987217650809940457434589129625939659246309 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (107907298458713987978268002647039615299104384940554651374667608880628720773961212456149516343701174707001301260947597688987217650809940457434589129625939659246309 : Int) * 1099511627776 ≤ (348034097317 : Int) * 340901452737278295763835150492699863887758310836714182527484294466672142275959579300797618257063421794586863098064537321126284032000000000000000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082P06LogY) * q11EdgeS005G005082P06LogP6) / ((1 : Rat) - (q11EdgeS005G005082P06LogY ^ 2))))) + ((q11EdgeS005G005082P06LogUp - q11EdgeS005G005082P06LogDown) / q11EdgeS005G005082P06LogDown)) + ((q11EdgeS005G005082P06LogK : Rat) * L2.hi))) = N3.frac (348034097317) 1099511627776 := root129_rup_cert (348034097317 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G005082P06LogPositive.lo = N3.frac (174017047925) (549755813888) := by simp only [q11EdgeS005G005082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G005082P06LogPositive.hi = N3.frac (348034097317) (1099511627776) := by simp only [q11EdgeS005G005082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (348034095850 : Int) * 549755813888 = (174017047925 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082P06LogY) * q11EdgeS005G005082P06LogP6) / ((1 : Rat) - (q11EdgeS005G005082P06LogY ^ 2))))) + ((q11EdgeS005G005082P06LogK : Rat) * L2.lo))) = q11EdgeS005G005082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (348034097317 : Int) * 1099511627776 = (348034097317 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G005082P06LogY * q11EdgeS005G005082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082P06LogY) * q11EdgeS005G005082P06LogP6) / ((1 : Rat) - (q11EdgeS005G005082P06LogY ^ 2))))) + ((q11EdgeS005G005082P06LogUp - q11EdgeS005G005082P06LogDown) / q11EdgeS005G005082P06LogDown)) + ((q11EdgeS005G005082P06LogK : Rat) * L2.hi))) = q11EdgeS005G005082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G005082P06LogValue : QI := ⟨((174017047925 : Rat) / 549755813888), ((348034097317 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G005082P06LogValue_exact : logI q11EdgeS005G005082P06LogArgument = q11EdgeS005G005082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G005082P06LogArgument q11EdgeS005G005082P06LogK q11EdgeS005G005082P06LogPositive q11EdgeS005G005082P06LogValue q11EdgeS005G005082P06LogK_exact q11EdgeS005G005082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P06LogArgument = N3.frac (174295382413545642384412369056906140391201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (127003709306597597437112105862930025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 127003709306597597437112105862930025000000 < (174295382413545642384412369056906140391201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G005082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082P06LogPositive.lo = N3.frac (174017047925) (549755813888) := by simp only [q11EdgeS005G005082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G005082P06LogPositive.hi = N3.frac (348034097317) (1099511627776) := by simp only [q11EdgeS005G005082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G005082P06LogValue.lo = N3.frac (174017047925) (549755813888) := by simp only [q11EdgeS005G005082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G005082P06LogValue.hi = N3.frac (348034097317) (1099511627776) := by simp only [q11EdgeS005G005082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (174017047925 : Int) * 549755813888 = (174017047925 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G005082P06LogPositive.lo = q11EdgeS005G005082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (348034097317 : Int) * 1099511627776 = (348034097317 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G005082P06LogPositive.hi = q11EdgeS005G005082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G005082P06AtanMagnitude : Rat := ((33805519097116171867 : Rat) / 134993853490000000000)
def q11EdgeS005G005082P06AtanReduced : Rat := ((33805519097116171867 : Rat) / 134993853490000000000)
def q11EdgeS005G005082P06AtanRatio : Rat := ((228222898464687468 : Rat) / 573780933057116171867)
def q11EdgeS005G005082P06AtanDown : Rat := ((218666843 : Rat) / 549755813888)
def q11EdgeS005G005082P06AtanUp : Rat := ((437333687 : Rat) / 1099511627776)
def q11EdgeS005G005082P06AtanIndex : Nat := 1
theorem q11EdgeS005G005082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G005082P06AtanArgument = q11EdgeS005G005082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G005082P06AtanArgument = N3.frac (33805519097116171867) (134993853490000000000) := by simp only [q11EdgeS005G005082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (134993853490000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 134993853490000000000 ≤ (33805519097116171867 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G005082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G005082P06AtanMagnitude = N3.frac (33805519097116171867) (134993853490000000000) := by simp only [q11EdgeS005G005082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (134993853490000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (134993853490000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (33805519097116171867 : Int) * 134993853490000000000 = (33805519097116171867 : Int) * 134993853490000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G005082P06AtanArgument = q11EdgeS005G005082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G005082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G005082P06AtanMagnitude = q11EdgeS005G005082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G005082P06AtanMagnitude = N3.frac (33805519097116171867) (134993853490000000000) := by simp only [q11EdgeS005G005082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (134993853490000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (33805519097116171867 : Int) * 1 ≤ (1 : Int) * 134993853490000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G005082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G005082P06AtanReduced = N3.frac (33805519097116171867) (134993853490000000000) := by simp only [q11EdgeS005G005082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (134993853490000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (134993853490000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (33805519097116171867 : Int) * 134993853490000000000 = (33805519097116171867 : Int) * 134993853490000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G005082P06AtanMagnitude = q11EdgeS005G005082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G005082P06AtanIndex_exact : atIdx q11EdgeS005G005082P06AtanReduced = q11EdgeS005G005082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G005082P06AtanReduced = N3.frac (33805519097116171867) (134993853490000000000) := by simp only [q11EdgeS005G005082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (134993853490000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 134993853490000000000 ≤ (33805519097116171867 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G005082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (134993853490000000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (33805519097116171867 : Int) * 8 < (3 : Int) * 134993853490000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G005082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G005082P06AtanIndex]
theorem q11EdgeS005G005082P06AtanRatio_exact : (q11EdgeS005G005082P06AtanReduced - (q11EdgeS005G005082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G005082P06AtanReduced * ((q11EdgeS005G005082P06AtanIndex : Rat) / 4)) = q11EdgeS005G005082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G005082P06AtanReduced = N3.frac (33805519097116171867) (134993853490000000000) := by simp only [q11EdgeS005G005082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G005082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G005082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G005082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G005082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (134993853490000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (134993853490000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((33805519097116171867 : Int) * 4 - (1 : Int) * 134993853490000000000) * (134993853490000000000 : Int) = (57055724616171867 : Int) * 134993853490000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G005082P06AtanReduced - ((q11EdgeS005G005082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (57055724616171867) (134993853490000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (134993853490000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (539975413960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (33805519097116171867 : Int) * (1 : Int) * (539975413960000000000 : Int) = (33805519097116171867 : Int) * 134993853490000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082P06AtanReduced * ((q11EdgeS005G005082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (33805519097116171867) (539975413960000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (539975413960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (539975413960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 539975413960000000000 + (33805519097116171867 : Int) * 1) * (539975413960000000000 : Int) = (573780933057116171867 : Int) * 1 * 539975413960000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G005082P06AtanReduced * ((q11EdgeS005G005082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (573780933057116171867) (539975413960000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (134993853490000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (539975413960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (573780933057116171867 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (573780933057116171867 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (57055724616171867 : Int) * 539975413960000000000 * (573780933057116171867 : Int) = (228222898464687468 : Int) * 134993853490000000000 * (573780933057116171867 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G005082P06AtanReduced - ((q11EdgeS005G005082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G005082P06AtanReduced * ((q11EdgeS005G005082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (228222898464687468) (573780933057116171867) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G005082P06AtanRatio = N3.frac (228222898464687468) (573780933057116171867) := by simp only [q11EdgeS005G005082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (573780933057116171867 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (573780933057116171867 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (228222898464687468 : Int) * 573780933057116171867 = (228222898464687468 : Int) * 573780933057116171867 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G005082P06AtanReduced - ((q11EdgeS005G005082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G005082P06AtanReduced * ((q11EdgeS005G005082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G005082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G005082P06AtanDown_exact : rdn q11EdgeS005G005082P06AtanRatio = q11EdgeS005G005082P06AtanDown := by
  have hBridge1 : q11EdgeS005G005082P06AtanRatio = N3.frac (228222898464687468) (573780933057116171867) := by simp only [q11EdgeS005G005082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (573780933057116171867 : Nat) := by decide +kernel
  have hInt3 : (437333686 : Int) * 573780933057116171867 ≤ (228222898464687468 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (228222898464687468 : Int) * 1099511627776 < ((437333686 : Int)+1) * 573780933057116171867 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G005082P06AtanRatio) = N3.frac (437333686) 1099511627776 := root129_rdn_cert (437333686 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G005082P06AtanDown = N3.frac (218666843) (549755813888) := by simp only [q11EdgeS005G005082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (437333686 : Int) * 549755813888 = (218666843 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G005082P06AtanRatio) = q11EdgeS005G005082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G005082P06AtanUp_exact : rup q11EdgeS005G005082P06AtanRatio = q11EdgeS005G005082P06AtanUp := by
  have hBridge1 : q11EdgeS005G005082P06AtanRatio = N3.frac (228222898464687468) (573780933057116171867) := by simp only [q11EdgeS005G005082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (573780933057116171867 : Nat) := by decide +kernel
  have hInt3 : ((437333687 : Int)-1) * 573780933057116171867 < (228222898464687468 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (228222898464687468 : Int) * 1099511627776 ≤ (437333687 : Int) * 573780933057116171867 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G005082P06AtanRatio) = N3.frac (437333687) 1099511627776 := root129_rup_cert (437333687 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G005082P06AtanUp = N3.frac (437333687) (1099511627776) := by simp only [q11EdgeS005G005082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (437333687 : Int) * 1099511627776 = (437333687 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G005082P06AtanRatio) = q11EdgeS005G005082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G005082P06AtanH0 : Rat := ((8737788433318817000433026831414432778743125831368607519194947247552863033827871431494029016657777642860618357673310605277 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G005082P06AtanH1 : Rat := ((9636971844938387451374617694626060497204348402935856804434173847882756057983521941754282034984667 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G005082P06AtanH2 : Rat := ((19131638711330079941408258641378318898896854870290802447798501068948689837 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G005082P06AtanH3 : Rat := ((9043040268238555195083553988754623249183182408015 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G005082P06AtanH4 : Rat := ((3324545573603536182162143 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G005082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G005082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G005082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G005082P06AtanP1 : Rat := ((47815188227586649 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G005082P06AtanP2 : Rat := ((2286292225239540868245706803049201 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G005082P06AtanP3 : Rat := ((109319493093096577825872029483267439007258637717449 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G005082P06AtanP4 : Rat := ((5227132139190771474337197534441896143336643141557594849831226738401 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G005082P06AtanP5 : Rat := ((249936307125874393349099527071668022084809767570497302068437527140017743339883208249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G005082P06AtanP6 : Rat := ((11950751570131590384585717894872344483299038967359480555733481467751516188775455507735173228759067601 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G005082P06AtanH6_exact : hsum (-q11EdgeS005G005082P06AtanDown ^ 2) 6 0 = q11EdgeS005G005082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G005082P06AtanDown = N3.frac (218666843) (549755813888) := by simp only [q11EdgeS005G005082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (218666843 : Int) * (218666843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (47815188227586649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanDown) = N3.frac (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P06AtanDown ^ 2) = (q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanDown) := pow_two q11EdgeS005G005082P06AtanDown
  have hBridge8 : (q11EdgeS005G005082P06AtanDown ^ 2) = N3.frac (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P06AtanDown ^ 2)) = N3.frac (-47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G005082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G005082P06AtanH5_exact : hsum (-q11EdgeS005G005082P06AtanDown ^ 2) 5 1 = q11EdgeS005G005082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G005082P06AtanDown = N3.frac (218666843) (549755813888) := by simp only [q11EdgeS005G005082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (218666843 : Int) * (218666843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (47815188227586649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanDown) = N3.frac (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P06AtanDown ^ 2) = (q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanDown) := pow_two q11EdgeS005G005082P06AtanDown
  have hBridge8 : (q11EdgeS005G005082P06AtanDown ^ 2) = N3.frac (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P06AtanDown ^ 2)) = N3.frac (-47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-47815188227586649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P06AtanDown ^ 2)) * q11EdgeS005G005082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G005082P06AtanDown ^ 2)) * q11EdgeS005G005082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G005082P06AtanDown ^ 2)) * q11EdgeS005G005082P06AtanH6)) = q11EdgeS005G005082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P06AtanDown ^ 2) 5 0 q11EdgeS005G005082P06AtanH6 q11EdgeS005G005082P06AtanH5 q11EdgeS005G005082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5ecbb007fc827737 : q11EdgeS005G005082P06AtanH4 = N3.frac (3324545573603536182162143) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G005082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P06AtanH4_exact : hsum (-q11EdgeS005G005082P06AtanDown ^ 2) 4 2 = q11EdgeS005G005082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G005082P06AtanDown = N3.frac (218666843) (549755813888) := by simp only [q11EdgeS005G005082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (218666843 : Int) * (218666843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (47815188227586649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanDown) = N3.frac (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P06AtanDown ^ 2) = (q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanDown) := pow_two q11EdgeS005G005082P06AtanDown
  have hBridge8 : (q11EdgeS005G005082P06AtanDown ^ 2) = N3.frac (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P06AtanDown ^ 2)) = N3.frac (-47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P06AtanH4 = N3.frac (3324545573603536182162143) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5ecbb007fc827737
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-47815188227586649 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-47815188227586649 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P06AtanDown ^ 2)) * q11EdgeS005G005082P06AtanH5) = N3.frac (-47815188227586649) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-47815188227586649 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324545573603536182162143 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G005082P06AtanDown ^ 2)) * q11EdgeS005G005082P06AtanH5)) = N3.frac (3324545573603536182162143) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324545573603536182162143 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324545573603536182162143 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G005082P06AtanDown ^ 2)) * q11EdgeS005G005082P06AtanH5)) = q11EdgeS005G005082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P06AtanDown ^ 2) 4 1 q11EdgeS005G005082P06AtanH5 q11EdgeS005G005082P06AtanH4 q11EdgeS005G005082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1cead0e888405dfa : q11EdgeS005G005082P06AtanH3 = N3.frac (9043040268238555195083553988754623249183182408015) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G005082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P06AtanH3_exact : hsum (-q11EdgeS005G005082P06AtanDown ^ 2) 3 3 = q11EdgeS005G005082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G005082P06AtanDown = N3.frac (218666843) (549755813888) := by simp only [q11EdgeS005G005082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (218666843 : Int) * (218666843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (47815188227586649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanDown) = N3.frac (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P06AtanDown ^ 2) = (q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanDown) := pow_two q11EdgeS005G005082P06AtanDown
  have hBridge8 : (q11EdgeS005G005082P06AtanDown ^ 2) = N3.frac (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P06AtanDown ^ 2)) = N3.frac (-47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P06AtanH3 = N3.frac (9043040268238555195083553988754623249183182408015) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1cead0e888405dfa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P06AtanH4 = N3.frac (3324545573603536182162143) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5ecbb007fc827737
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-47815188227586649 : Int) * (3324545573603536182162143 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-158963772373043106559096768276419700028807 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P06AtanDown ^ 2)) * q11EdgeS005G005082P06AtanH4) = N3.frac (-158963772373043106559096768276419700028807) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-158963772373043106559096768276419700028807 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9043040268238555195083553988754623249183182408015 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G005082P06AtanDown ^ 2)) * q11EdgeS005G005082P06AtanH4)) = N3.frac (9043040268238555195083553988754623249183182408015) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9043040268238555195083553988754623249183182408015 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9043040268238555195083553988754623249183182408015 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G005082P06AtanDown ^ 2)) * q11EdgeS005G005082P06AtanH4)) = q11EdgeS005G005082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P06AtanDown ^ 2) 3 2 q11EdgeS005G005082P06AtanH4 q11EdgeS005G005082P06AtanH3 q11EdgeS005G005082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_44af13f9d487f50e : q11EdgeS005G005082P06AtanH2 = N3.frac (19131638711330079941408258641378318898896854870290802447798501068948689837) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G005082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P06AtanH2_exact : hsum (-q11EdgeS005G005082P06AtanDown ^ 2) 2 4 = q11EdgeS005G005082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G005082P06AtanDown = N3.frac (218666843) (549755813888) := by simp only [q11EdgeS005G005082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (218666843 : Int) * (218666843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (47815188227586649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanDown) = N3.frac (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P06AtanDown ^ 2) = (q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanDown) := pow_two q11EdgeS005G005082P06AtanDown
  have hBridge8 : (q11EdgeS005G005082P06AtanDown ^ 2) = N3.frac (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P06AtanDown ^ 2)) = N3.frac (-47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P06AtanH2 = N3.frac (19131638711330079941408258641378318898896854870290802447798501068948689837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_44af13f9d487f50e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P06AtanH3 = N3.frac (9043040268238555195083553988754623249183182408015) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1cead0e888405dfa
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-47815188227586649 : Int) * (9043040268238555195083553988754623249183182408015 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-432394672575472176921770719131059523840113101816622403215884591735 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P06AtanDown ^ 2)) * q11EdgeS005G005082P06AtanH3) = N3.frac (-432394672575472176921770719131059523840113101816622403215884591735) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-432394672575472176921770719131059523840113101816622403215884591735 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131638711330079941408258641378318898896854870290802447798501068948689837 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G005082P06AtanDown ^ 2)) * q11EdgeS005G005082P06AtanH3)) = N3.frac (19131638711330079941408258641378318898896854870290802447798501068948689837) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131638711330079941408258641378318898896854870290802447798501068948689837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131638711330079941408258641378318898896854870290802447798501068948689837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G005082P06AtanDown ^ 2)) * q11EdgeS005G005082P06AtanH3)) = q11EdgeS005G005082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P06AtanDown ^ 2) 2 3 q11EdgeS005G005082P06AtanH3 q11EdgeS005G005082P06AtanH2 q11EdgeS005G005082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c039e561efc7d571 : q11EdgeS005G005082P06AtanH1 = N3.frac (9636971844938387451374617694626060497204348402935856804434173847882756057983521941754282034984667) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G005082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P06AtanH1_exact : hsum (-q11EdgeS005G005082P06AtanDown ^ 2) 1 5 = q11EdgeS005G005082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G005082P06AtanDown = N3.frac (218666843) (549755813888) := by simp only [q11EdgeS005G005082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (218666843 : Int) * (218666843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (47815188227586649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanDown) = N3.frac (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P06AtanDown ^ 2) = (q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanDown) := pow_two q11EdgeS005G005082P06AtanDown
  have hBridge8 : (q11EdgeS005G005082P06AtanDown ^ 2) = N3.frac (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P06AtanDown ^ 2)) = N3.frac (-47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P06AtanH1 = N3.frac (9636971844938387451374617694626060497204348402935856804434173847882756057983521941754282034984667) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c039e561efc7d571
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P06AtanH2 = N3.frac (19131638711330079941408258641378318898896854870290802447798501068948689837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_44af13f9d487f50e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-47815188227586649 : Int) * (19131638711330079941408258641378318898896854870290802447798501068948689837 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-914782906084431046643756098457350822391290447684975330281158899345440852414794628943186213 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P06AtanDown ^ 2)) * q11EdgeS005G005082P06AtanH2) = N3.frac (-914782906084431046643756098457350822391290447684975330281158899345440852414794628943186213) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-914782906084431046643756098457350822391290447684975330281158899345440852414794628943186213 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636971844938387451374617694626060497204348402935856804434173847882756057983521941754282034984667 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G005082P06AtanDown ^ 2)) * q11EdgeS005G005082P06AtanH2)) = N3.frac (9636971844938387451374617694626060497204348402935856804434173847882756057983521941754282034984667) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636971844938387451374617694626060497204348402935856804434173847882756057983521941754282034984667 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636971844938387451374617694626060497204348402935856804434173847882756057983521941754282034984667 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G005082P06AtanDown ^ 2)) * q11EdgeS005G005082P06AtanH2)) = q11EdgeS005G005082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P06AtanDown ^ 2) 1 4 q11EdgeS005G005082P06AtanH2 q11EdgeS005G005082P06AtanH1 q11EdgeS005G005082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_452ffe950f80cf2f : q11EdgeS005G005082P06AtanH0 = N3.frac (8737788433318817000433026831414432778743125831368607519194947247552863033827871431494029016657777642860618357673310605277) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G005082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P06AtanH0_exact : hsum (-q11EdgeS005G005082P06AtanDown ^ 2) 0 6 = q11EdgeS005G005082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G005082P06AtanDown = N3.frac (218666843) (549755813888) := by simp only [q11EdgeS005G005082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (218666843 : Int) * (218666843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (47815188227586649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanDown) = N3.frac (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P06AtanDown ^ 2) = (q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanDown) := pow_two q11EdgeS005G005082P06AtanDown
  have hBridge8 : (q11EdgeS005G005082P06AtanDown ^ 2) = N3.frac (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P06AtanDown ^ 2)) = N3.frac (-47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P06AtanH0 = N3.frac (8737788433318817000433026831414432778743125831368607519194947247552863033827871431494029016657777642860618357673310605277) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_452ffe950f80cf2f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P06AtanH1 = N3.frac (9636971844938387451374617694626060497204348402935856804434173847882756057983521941754282034984667) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c039e561efc7d571
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-47815188227586649 : Int) * (9636971844938387451374617694626060497204348402935856804434173847882756057983521941754282034984667 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-460793622709681973101193415018671357149249809933889266297772668226219349993693198668025501249644659465457128910883 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P06AtanDown ^ 2)) * q11EdgeS005G005082P06AtanH1) = N3.frac (-460793622709681973101193415018671357149249809933889266297772668226219349993693198668025501249644659465457128910883) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-460793622709681973101193415018671357149249809933889266297772668226219349993693198668025501249644659465457128910883 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737788433318817000433026831414432778743125831368607519194947247552863033827871431494029016657777642860618357673310605277 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G005082P06AtanDown ^ 2)) * q11EdgeS005G005082P06AtanH1)) = N3.frac (8737788433318817000433026831414432778743125831368607519194947247552863033827871431494029016657777642860618357673310605277) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737788433318817000433026831414432778743125831368607519194947247552863033827871431494029016657777642860618357673310605277 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737788433318817000433026831414432778743125831368607519194947247552863033827871431494029016657777642860618357673310605277 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G005082P06AtanDown ^ 2)) * q11EdgeS005G005082P06AtanH1)) = q11EdgeS005G005082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P06AtanDown ^ 2) 0 5 q11EdgeS005G005082P06AtanH1 q11EdgeS005G005082P06AtanH0 q11EdgeS005G005082P06AtanH1_exact hBridge33
theorem q11EdgeS005G005082P06AtanP0_exact : (q11EdgeS005G005082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G005082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G005082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G005082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_db400e404d377eaa : q11EdgeS005G005082P06AtanP1 = N3.frac (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G005082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P06AtanP1_exact : (q11EdgeS005G005082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G005082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G005082P06AtanP1 = N3.frac (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_db400e404d377eaa
  have hBridge2 : q11EdgeS005G005082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P06AtanDown = N3.frac (218666843) (549755813888) := by simp only [q11EdgeS005G005082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (218666843 : Int) * (218666843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (47815188227586649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanDown) = N3.frac (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P06AtanDown ^ 2) = (q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanDown) := pow_two q11EdgeS005G005082P06AtanDown
  have hBridge10 : (q11EdgeS005G005082P06AtanDown ^ 2) = N3.frac (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (47815188227586649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (47815188227586649 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P06AtanP0 * (q11EdgeS005G005082P06AtanDown ^ 2)) = N3.frac (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47815188227586649 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (47815188227586649 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P06AtanP0 * (q11EdgeS005G005082P06AtanDown ^ 2)) = q11EdgeS005G005082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P06AtanDown ^ 2) 0 q11EdgeS005G005082P06AtanP0 q11EdgeS005G005082P06AtanP1 q11EdgeS005G005082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_460a625363356acb : q11EdgeS005G005082P06AtanP2 = N3.frac (2286292225239540868245706803049201) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G005082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P06AtanP2_exact : (q11EdgeS005G005082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G005082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G005082P06AtanP2 = N3.frac (2286292225239540868245706803049201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_460a625363356acb
  have hBridge2 : q11EdgeS005G005082P06AtanP1 = N3.frac (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_db400e404d377eaa
  have hBridge3 : q11EdgeS005G005082P06AtanDown = N3.frac (218666843) (549755813888) := by simp only [q11EdgeS005G005082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (218666843 : Int) * (218666843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (47815188227586649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanDown) = N3.frac (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P06AtanDown ^ 2) = (q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanDown) := pow_two q11EdgeS005G005082P06AtanDown
  have hBridge10 : (q11EdgeS005G005082P06AtanDown ^ 2) = N3.frac (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47815188227586649 : Int) * (47815188227586649 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2286292225239540868245706803049201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P06AtanP1 * (q11EdgeS005G005082P06AtanDown ^ 2)) = N3.frac (2286292225239540868245706803049201) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2286292225239540868245706803049201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2286292225239540868245706803049201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P06AtanP1 * (q11EdgeS005G005082P06AtanDown ^ 2)) = q11EdgeS005G005082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P06AtanDown ^ 2) 1 q11EdgeS005G005082P06AtanP1 q11EdgeS005G005082P06AtanP2 q11EdgeS005G005082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_78e1c5423fe1c329 : q11EdgeS005G005082P06AtanP3 = N3.frac (109319493093096577825872029483267439007258637717449) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G005082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P06AtanP3_exact : (q11EdgeS005G005082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G005082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G005082P06AtanP3 = N3.frac (109319493093096577825872029483267439007258637717449) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_78e1c5423fe1c329
  have hBridge2 : q11EdgeS005G005082P06AtanP2 = N3.frac (2286292225239540868245706803049201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_460a625363356acb
  have hBridge3 : q11EdgeS005G005082P06AtanDown = N3.frac (218666843) (549755813888) := by simp only [q11EdgeS005G005082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (218666843 : Int) * (218666843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (47815188227586649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanDown) = N3.frac (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P06AtanDown ^ 2) = (q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanDown) := pow_two q11EdgeS005G005082P06AtanDown
  have hBridge10 : (q11EdgeS005G005082P06AtanDown ^ 2) = N3.frac (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2286292225239540868245706803049201 : Int) * (47815188227586649 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (109319493093096577825872029483267439007258637717449 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P06AtanP2 * (q11EdgeS005G005082P06AtanDown ^ 2)) = N3.frac (109319493093096577825872029483267439007258637717449) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (109319493093096577825872029483267439007258637717449 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (109319493093096577825872029483267439007258637717449 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P06AtanP2 * (q11EdgeS005G005082P06AtanDown ^ 2)) = q11EdgeS005G005082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P06AtanDown ^ 2) 2 q11EdgeS005G005082P06AtanP2 q11EdgeS005G005082P06AtanP3 q11EdgeS005G005082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_80545c964bf90cfa : q11EdgeS005G005082P06AtanP4 = N3.frac (5227132139190771474337197534441896143336643141557594849831226738401) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G005082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P06AtanP4_exact : (q11EdgeS005G005082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G005082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G005082P06AtanP4 = N3.frac (5227132139190771474337197534441896143336643141557594849831226738401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_80545c964bf90cfa
  have hBridge2 : q11EdgeS005G005082P06AtanP3 = N3.frac (109319493093096577825872029483267439007258637717449) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_78e1c5423fe1c329
  have hBridge3 : q11EdgeS005G005082P06AtanDown = N3.frac (218666843) (549755813888) := by simp only [q11EdgeS005G005082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (218666843 : Int) * (218666843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (47815188227586649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanDown) = N3.frac (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P06AtanDown ^ 2) = (q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanDown) := pow_two q11EdgeS005G005082P06AtanDown
  have hBridge10 : (q11EdgeS005G005082P06AtanDown ^ 2) = N3.frac (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (109319493093096577825872029483267439007258637717449 : Int) * (47815188227586649 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (5227132139190771474337197534441896143336643141557594849831226738401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P06AtanP3 * (q11EdgeS005G005082P06AtanDown ^ 2)) = N3.frac (5227132139190771474337197534441896143336643141557594849831226738401) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5227132139190771474337197534441896143336643141557594849831226738401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (5227132139190771474337197534441896143336643141557594849831226738401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P06AtanP3 * (q11EdgeS005G005082P06AtanDown ^ 2)) = q11EdgeS005G005082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P06AtanDown ^ 2) 3 q11EdgeS005G005082P06AtanP3 q11EdgeS005G005082P06AtanP4 q11EdgeS005G005082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_725a78d2bc096015 : q11EdgeS005G005082P06AtanP5 = N3.frac (249936307125874393349099527071668022084809767570497302068437527140017743339883208249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G005082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P06AtanP5_exact : (q11EdgeS005G005082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G005082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G005082P06AtanP5 = N3.frac (249936307125874393349099527071668022084809767570497302068437527140017743339883208249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_725a78d2bc096015
  have hBridge2 : q11EdgeS005G005082P06AtanP4 = N3.frac (5227132139190771474337197534441896143336643141557594849831226738401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_80545c964bf90cfa
  have hBridge3 : q11EdgeS005G005082P06AtanDown = N3.frac (218666843) (549755813888) := by simp only [q11EdgeS005G005082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (218666843 : Int) * (218666843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (47815188227586649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanDown) = N3.frac (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P06AtanDown ^ 2) = (q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanDown) := pow_two q11EdgeS005G005082P06AtanDown
  have hBridge10 : (q11EdgeS005G005082P06AtanDown ^ 2) = N3.frac (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5227132139190771474337197534441896143336643141557594849831226738401 : Int) * (47815188227586649 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (249936307125874393349099527071668022084809767570497302068437527140017743339883208249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P06AtanP4 * (q11EdgeS005G005082P06AtanDown ^ 2)) = N3.frac (249936307125874393349099527071668022084809767570497302068437527140017743339883208249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (249936307125874393349099527071668022084809767570497302068437527140017743339883208249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (249936307125874393349099527071668022084809767570497302068437527140017743339883208249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P06AtanP4 * (q11EdgeS005G005082P06AtanDown ^ 2)) = q11EdgeS005G005082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P06AtanDown ^ 2) 4 q11EdgeS005G005082P06AtanP4 q11EdgeS005G005082P06AtanP5 q11EdgeS005G005082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b6ac193306feebb6 : q11EdgeS005G005082P06AtanP6 = N3.frac (11950751570131590384585717894872344483299038967359480555733481467751516188775455507735173228759067601) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G005082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P06AtanP6_exact : (q11EdgeS005G005082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G005082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G005082P06AtanP6 = N3.frac (11950751570131590384585717894872344483299038967359480555733481467751516188775455507735173228759067601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b6ac193306feebb6
  have hBridge2 : q11EdgeS005G005082P06AtanP5 = N3.frac (249936307125874393349099527071668022084809767570497302068437527140017743339883208249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_725a78d2bc096015
  have hBridge3 : q11EdgeS005G005082P06AtanDown = N3.frac (218666843) (549755813888) := by simp only [q11EdgeS005G005082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (218666843 : Int) * (218666843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (47815188227586649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanDown) = N3.frac (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P06AtanDown ^ 2) = (q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanDown) := pow_two q11EdgeS005G005082P06AtanDown
  have hBridge10 : (q11EdgeS005G005082P06AtanDown ^ 2) = N3.frac (47815188227586649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (249936307125874393349099527071668022084809767570497302068437527140017743339883208249 : Int) * (47815188227586649 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (11950751570131590384585717894872344483299038967359480555733481467751516188775455507735173228759067601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P06AtanP5 * (q11EdgeS005G005082P06AtanDown ^ 2)) = N3.frac (11950751570131590384585717894872344483299038967359480555733481467751516188775455507735173228759067601) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11950751570131590384585717894872344483299038967359480555733481467751516188775455507735173228759067601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (11950751570131590384585717894872344483299038967359480555733481467751516188775455507735173228759067601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P06AtanP5 * (q11EdgeS005G005082P06AtanDown ^ 2)) = q11EdgeS005G005082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P06AtanDown ^ 2) 5 q11EdgeS005G005082P06AtanP5 q11EdgeS005G005082P06AtanP6 q11EdgeS005G005082P06AtanP5_exact hBridge19
def q11EdgeS005G005082P06AtanSeries : QI := ⟨((7507018289827339110062170478057989704481408630790097923706999429156067916267057968883794558888457485259882515626884452695239494733276232096836952586968797 : Rat) / (45045 * 2 ^ 507)), ((7507018306992764335768209304057018905657351574778511500743498688105882788103865591537391271165646337452303291567414140234548874205380748126008371820896547 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G005082P06AtanShifted : QI := ⟨((441659216851980906232600271020221546747921915395987703664394830143803649768720975231837220772941582153981750907100437376365797033340075882541348475626325652058047029470797 : Rat) / (4295825958251953125 * 2 ^ 507)), ((441659216853617928752994902223755248367839826944292243321301506564562501521293909544627283248927454572892726125968553754559452256730916987627997454568999914839411373349299 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G005082P06AtanPositive : QI := ⟨((441659216851980906232600271020221546747921915395987703664394830143803649768720975231837220772941582153981750907100437376365797033340075882541348475626325652058047029470797 : Rat) / (4295825958251953125 * 2 ^ 507)), ((441659216853617928752994902223755248367839826944292243321301506564562501521293909544627283248927454572892726125968553754559452256730916987627997454568999914839411373349299 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G005082P06AtanValue : QI := ⟨((269794222327 : Rat) / 1099511627776), ((269794222329 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_625562a5ce510c9e : q11EdgeS005G005082P06AtanSeries.lo = N3.frac (7507018289827339110062170478057989704481408630790097923706999429156067916267057968883794558888457485259882515626884452695239494733276232096836952586968797) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G005082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0466afb655e87222 : q11EdgeS005G005082P06AtanSeries.hi = N3.frac (7507018306992764335768209304057018905657351574778511500743498688105882788103865591537391271165646337452303291567414140234548874205380748126008371820896547) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G005082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P06AtanSeries_exact : atser q11EdgeS005G005082P06AtanRatio = q11EdgeS005G005082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G005082P06AtanRatio q11EdgeS005G005082P06AtanDown q11EdgeS005G005082P06AtanUp q11EdgeS005G005082P06AtanH0 q11EdgeS005G005082P06AtanP6 q11EdgeS005G005082P06AtanSeries
    q11EdgeS005G005082P06AtanDown_exact q11EdgeS005G005082P06AtanUp_exact q11EdgeS005G005082P06AtanH0_exact q11EdgeS005G005082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P06AtanDown = N3.frac (218666843) (549755813888) := by simp only [q11EdgeS005G005082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082P06AtanUp = N3.frac (437333687) (1099511627776) := by simp only [q11EdgeS005G005082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G005082P06AtanH0 = N3.frac (8737788433318817000433026831414432778743125831368607519194947247552863033827871431494029016657777642860618357673310605277) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_452ffe950f80cf2f
  have hBridge7 : q11EdgeS005G005082P06AtanP6 = N3.frac (11950751570131590384585717894872344483299038967359480555733481467751516188775455507735173228759067601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b6ac193306feebb6
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (218666843 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G005082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (218666843 : Int) * (8737788433318817000433026831414432778743125831368607519194947247552863033827871431494029016657777642860618357673310605277 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (1910664611515741725979419610159687240363476833497123775528421016173924035218542851334690098422950648560312905300267655414340730511 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanH0) = N3.frac (1910664611515741725979419610159687240363476833497123775528421016173924035218542851334690098422950648560312905300267655414340730511) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (218666843 : Int) * (11950751570131590384585717894872344483299038967359480555733481467751516188775455507735173228759067601 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2613233117317967963966514794960341456171467075926477659242125941952230353462920891763412409990862119934253643 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanP6) = N3.frac (2613233117317967963966514794960341456171467075926477659242125941952230353462920891763412409990862119934253643) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (2613233117317967963966514794960341456171467075926477659242125941952230353462920891763412409990862119934253643 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2613233117317967963966514794960341456171467075926477659242125941952230353462920891763412409990862119934253643 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanP6) / (13 : Rat)) = N3.frac (2613233117317967963966514794960341456171467075926477659242125941952230353462920891763412409990862119934253643) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1910664611515741725979419610159687240363476833497123775528421016173924035218542851334690098422950648560312905300267655414340730511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2613233117317967963966514794960341456171467075926477659242125941952230353462920891763412409990862119934253643 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (7507018289827339110062170478057989704481408630790097923706999429156067916267057968883794558888457485259882515626884452695239494733276232096836952586968797 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanH0) - ((q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanP6) / (13 : Rat))) = N3.frac (7507018289827339110062170478057989704481408630790097923706999429156067916267057968883794558888457485259882515626884452695239494733276232096836952586968797) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1910664611515741725979419610159687240363476833497123775528421016173924035218542851334690098422950648560312905300267655414340730511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2613233117317967963966514794960341456171467075926477659242125941952230353462920891763412409990862119934253643 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (7507018289827339110062170478057989704481426740495600937224989717103596991433349237150630729378636033192660244583233950737019415181277468771328096964714787 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanH0) + ((q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanP6) / (13 : Rat))) = N3.frac (7507018289827339110062170478057989704481426740495600937224989717103596991433349237150630729378636033192660244583233950737019415181277468771328096964714787) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((437333687 : Int) * 549755813888 - (218666843 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G005082P06AtanUp - q11EdgeS005G005082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((7507018289827339110062170478057989704481426740495600937224989717103596991433349237150630729378636033192660244583233950737019415181277468771328096964714787 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (7507018306992764335768209304057018905657351574778511500743498688105882788103865591537391271165646337452303291567414140234548874205380748126008371820896547 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanH0) + ((q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G005082P06AtanUp - q11EdgeS005G005082P06AtanDown)) = N3.frac (7507018306992764335768209304057018905657351574778511500743498688105882788103865591537391271165646337452303291567414140234548874205380748126008371820896547) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G005082P06AtanSeries.lo = N3.frac (7507018289827339110062170478057989704481408630790097923706999429156067916267057968883794558888457485259882515626884452695239494733276232096836952586968797) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_625562a5ce510c9e
  have hBridge52 : q11EdgeS005G005082P06AtanSeries.hi = N3.frac (7507018306992764335768209304057018905657351574778511500743498688105882788103865591537391271165646337452303291567414140234548874205380748126008371820896547) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0466afb655e87222
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (7507018289827339110062170478057989704481408630790097923706999429156067916267057968883794558888457485259882515626884452695239494733276232096836952586968797 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (7507018289827339110062170478057989704481408630790097923706999429156067916267057968883794558888457485259882515626884452695239494733276232096836952586968797 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanH0) - ((q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanP6) / (13 : Rat))) = q11EdgeS005G005082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (7507018306992764335768209304057018905657351574778511500743498688105882788103865591537391271165646337452303291567414140234548874205380748126008371820896547 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (7507018306992764335768209304057018905657351574778511500743498688105882788103865591537391271165646337452303291567414140234548874205380748126008371820896547 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanH0) + ((q11EdgeS005G005082P06AtanDown * q11EdgeS005G005082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G005082P06AtanUp - q11EdgeS005G005082P06AtanDown)) = q11EdgeS005G005082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7de4d63727837d2a : q11EdgeS005G005082P06AtanShifted.lo = N3.frac (441659216851980906232600271020221546747921915395987703664394830143803649768720975231837220772941582153981750907100437376365797033340075882541348475626325652058047029470797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G005082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_611f9cd992a0fc3b : q11EdgeS005G005082P06AtanShifted.hi = N3.frac (441659216853617928752994902223755248367839826944292243321301506564562501521293909544627283248927454572892726125968553754559452256730916987627997454568999914839411373349299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G005082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P06AtanShifted_exact : atanS q11EdgeS005G005082P06AtanReduced = q11EdgeS005G005082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G005082P06AtanReduced q11EdgeS005G005082P06AtanRatio q11EdgeS005G005082P06AtanIndex q11EdgeS005G005082P06AtanSeries q11EdgeS005G005082P06AtanShifted
    q11EdgeS005G005082P06AtanIndex_exact q11EdgeS005G005082P06AtanRatio_exact q11EdgeS005G005082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G005082P06AtanSeries.lo = N3.frac (7507018289827339110062170478057989704481408630790097923706999429156067916267057968883794558888457485259882515626884452695239494733276232096836952586968797) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_625562a5ce510c9e
  have hBridge9 : q11EdgeS005G005082P06AtanSeries.hi = N3.frac (7507018306992764335768209304057018905657351574778511500743498688105882788103865591537391271165646337452303291567414140234548874205380748126008371820896547) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0466afb655e87222
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (7507018289827339110062170478057989704481408630790097923706999429156067916267057968883794558888457485259882515626884452695239494733276232096836952586968797 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (441659216851980906232600271020221546747921915395987703664394830143803649768720975231837220772941582153981750907100437376365797033340075882541348475626325652058047029470797 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G005082P06AtanSeries.lo) = N3.frac (441659216851980906232600271020221546747921915395987703664394830143803649768720975231837220772941582153981750907100437376365797033340075882541348475626325652058047029470797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (7507018306992764335768209304057018905657351574778511500743498688105882788103865591537391271165646337452303291567414140234548874205380748126008371820896547 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (441659216853617928752994902223755248367839826944292243321301506564562501521293909544627283248927454572892726125968553754559452256730916987627997454568999914839411373349299 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G005082P06AtanSeries.hi) = N3.frac (441659216853617928752994902223755248367839826944292243321301506564562501521293909544627283248927454572892726125968553754559452256730916987627997454568999914839411373349299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G005082P06AtanShifted.lo = N3.frac (441659216851980906232600271020221546747921915395987703664394830143803649768720975231837220772941582153981750907100437376365797033340075882541348475626325652058047029470797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7de4d63727837d2a
  have hBridge21 : q11EdgeS005G005082P06AtanShifted.hi = N3.frac (441659216853617928752994902223755248367839826944292243321301506564562501521293909544627283248927454572892726125968553754559452256730916987627997454568999914839411373349299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_611f9cd992a0fc3b
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (441659216851980906232600271020221546747921915395987703664394830143803649768720975231837220772941582153981750907100437376365797033340075882541348475626325652058047029470797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (441659216851980906232600271020221546747921915395987703664394830143803649768720975231837220772941582153981750907100437376365797033340075882541348475626325652058047029470797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G005082P06AtanSeries.lo) = q11EdgeS005G005082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (441659216853617928752994902223755248367839826944292243321301506564562501521293909544627283248927454572892726125968553754559452256730916987627997454568999914839411373349299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (441659216853617928752994902223755248367839826944292243321301506564562501521293909544627283248927454572892726125968553754559452256730916987627997454568999914839411373349299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G005082P06AtanSeries.hi) = q11EdgeS005G005082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G005082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9974e819e2b0c4bd : q11EdgeS005G005082P06AtanPositive.lo = N3.frac (441659216851980906232600271020221546747921915395987703664394830143803649768720975231837220772941582153981750907100437376365797033340075882541348475626325652058047029470797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G005082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5ac216094fdff692 : q11EdgeS005G005082P06AtanPositive.hi = N3.frac (441659216853617928752994902223755248367839826944292243321301506564562501521293909544627283248927454572892726125968553754559452256730916987627997454568999914839411373349299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G005082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P06AtanPositive_exact : atanP q11EdgeS005G005082P06AtanMagnitude = q11EdgeS005G005082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G005082P06AtanMagnitude q11EdgeS005G005082P06AtanReduced q11EdgeS005G005082P06AtanShifted q11EdgeS005G005082P06AtanPositive
    q11EdgeS005G005082P06AtanReduced_exact q11EdgeS005G005082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P06AtanMagnitude = N3.frac (33805519097116171867) (134993853490000000000) := by simp only [q11EdgeS005G005082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (134993853490000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (33805519097116171867 : Int) * 1 ≤ (1 : Int) * 134993853490000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G005082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082P06AtanShifted.lo = N3.frac (441659216851980906232600271020221546747921915395987703664394830143803649768720975231837220772941582153981750907100437376365797033340075882541348475626325652058047029470797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7de4d63727837d2a
  have hBridge10 : q11EdgeS005G005082P06AtanShifted.hi = N3.frac (441659216853617928752994902223755248367839826944292243321301506564562501521293909544627283248927454572892726125968553754559452256730916987627997454568999914839411373349299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_611f9cd992a0fc3b
  have hBridge11 : q11EdgeS005G005082P06AtanPositive.lo = N3.frac (441659216851980906232600271020221546747921915395987703664394830143803649768720975231837220772941582153981750907100437376365797033340075882541348475626325652058047029470797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9974e819e2b0c4bd
  have hBridge12 : q11EdgeS005G005082P06AtanPositive.hi = N3.frac (441659216853617928752994902223755248367839826944292243321301506564562501521293909544627283248927454572892726125968553754559452256730916987627997454568999914839411373349299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5ac216094fdff692
  have hInt13 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (441659216851980906232600271020221546747921915395987703664394830143803649768720975231837220772941582153981750907100437376365797033340075882541348475626325652058047029470797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (441659216851980906232600271020221546747921915395987703664394830143803649768720975231837220772941582153981750907100437376365797033340075882541348475626325652058047029470797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G005082P06AtanShifted.lo = q11EdgeS005G005082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (441659216853617928752994902223755248367839826944292243321301506564562501521293909544627283248927454572892726125968553754559452256730916987627997454568999914839411373349299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (441659216853617928752994902223755248367839826944292243321301506564562501521293909544627283248927454572892726125968553754559452256730916987627997454568999914839411373349299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G005082P06AtanShifted.hi = q11EdgeS005G005082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G005082P06AtanValue_exact : atanI q11EdgeS005G005082P06AtanArgument = q11EdgeS005G005082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G005082P06AtanArgument q11EdgeS005G005082P06AtanMagnitude q11EdgeS005G005082P06AtanPositive q11EdgeS005G005082P06AtanValue
    q11EdgeS005G005082P06AtanMagnitude_exact q11EdgeS005G005082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P06AtanArgument = N3.frac (33805519097116171867) (134993853490000000000) := by simp only [q11EdgeS005G005082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (134993853490000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 134993853490000000000 ≤ (33805519097116171867 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G005082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082P06AtanPositive.lo = N3.frac (441659216851980906232600271020221546747921915395987703664394830143803649768720975231837220772941582153981750907100437376365797033340075882541348475626325652058047029470797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9974e819e2b0c4bd
  have hBridge10 : q11EdgeS005G005082P06AtanPositive.hi = N3.frac (441659216853617928752994902223755248367839826944292243321301506564562501521293909544627283248927454572892726125968553754559452256730916987627997454568999914839411373349299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5ac216094fdff692
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (269794222327 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (441659216851980906232600271020221546747921915395987703664394830143803649768720975231837220772941582153981750907100437376365797033340075882541348475626325652058047029470797 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1698495229536445730890775154878106765053138973368521208791926352647548608529702498757653103664280894912544525613317572346735222961377166913316580158255893812997453326057472 rfl
  have hInt13 : (441659216851980906232600271020221546747921915395987703664394830143803649768720975231837220772941582153981750907100437376365797033340075882541348475626325652058047029470797 : Int) * 1099511627776 < ((269794222327 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 101430062610547805910300649487117890850164749336677197485842930505409727152042683428832508015655051850903847024938572655830589063884155475442984359120106187002546673942527 rfl
  have hBridge14 : (rdn q11EdgeS005G005082P06AtanPositive.lo) = N3.frac (269794222327) 1099511627776 := root129_rdn_cert (269794222327 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((269794222329 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (441659216853617928752994902223755248367839826944292243321301506564562501521293909544627283248927454572892726125968553754559452256730916987627997454568999914839411373349299 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1698495233494523306578241581903513099124548101799127154824839637126727675264482845699130985680613876278376660229772912569958024639707936886945141702158576748975408518529023 rfl
  have hInt17 : (441659216853617928752994902223755248367839826944292243321301506564562501521293909544627283248927454572892726125968553754559452256730916987627997454568999914839411373349299 : Int) * 1099511627776 ≤ (269794222329 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 101430058652470230222834222461711556778755620906071251452929646026230660417262336487354625999322070485071712408483232432607787385553385501814422815217423251024591481470976 rfl
  have hBridge18 : (rup q11EdgeS005G005082P06AtanPositive.hi) = N3.frac (269794222329) 1099511627776 := root129_rup_cert (269794222329 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G005082P06AtanValue.lo = N3.frac (269794222327) (1099511627776) := by simp only [q11EdgeS005G005082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G005082P06AtanValue.hi = N3.frac (269794222329) (1099511627776) := by simp only [q11EdgeS005G005082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (269794222327 : Int) * 1099511627776 = (269794222327 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G005082P06AtanPositive.lo) = q11EdgeS005G005082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (269794222329 : Int) * 1099511627776 = (269794222329 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G005082P06AtanPositive.hi) = q11EdgeS005G005082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G005082P06 : EV := ⟨⟨((43216209337 : Rat) / 1099511627776), ((43216209549 : Rat) / 1099511627776)⟩, ⟨((174017047925 : Rat) / 1099511627776), ((348034097317 : Rat) / 2199023255552)⟩, ⟨((269794222327 : Rat) / 1099511627776), ((269794222329 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G005082P06AtU_exact : edge q11EdgeS005G005082P06U q11EdgeS005G005082Y = q11EdgeS005G005082P06 := by
  refine q11Edge082_exact q11EdgeS005G005082P06U q11EdgeS005G005082Y q11EdgeS005G005082P06LogArgument q11EdgeS005G005082P06AtanArgument q11EdgeS005G005082P06LogValue q11EdgeS005G005082P06AtanValue q11EdgeS005G005082P06
    q11EdgeS005G005082P06LogArgument_exact q11EdgeS005G005082P06AtanArgument_exact q11EdgeS005G005082P06LogValue_exact q11EdgeS005G005082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P06U = N3.frac (101416557291348515601) (356375797868763245000) := by simp only [q11EdgeS005G005082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 356375797868763245000 ≤ (101416557291348515601 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G005082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (71275159573752649 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 71275159573752649 ≤ (80996312094000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G005082P06LogValue.lo = N3.frac (174017047925) (549755813888) := by simp only [q11EdgeS005G005082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G005082P06LogValue.hi = N3.frac (348034097317) (1099511627776) := by simp only [q11EdgeS005G005082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (174017047925 : Int) * (1099511627776 : Int) = (174017047925 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P06LogValue.lo) = N3.frac (174017047925) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (348034097317 : Int) * (2199023255552 : Int) = (348034097317 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P06LogValue.hi) = N3.frac (348034097317) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G005082P06AtanValue.lo = N3.frac (269794222327) (1099511627776) := by simp only [q11EdgeS005G005082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G005082P06AtanValue.hi = N3.frac (269794222329) (1099511627776) := by simp only [q11EdgeS005G005082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((174017047925 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-925494579851 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P06LogValue.lo) - (1 : Rat)) = N3.frac (-925494579851) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (10590252259855530463078645760000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (101416557291348515601 : Int) * (-925494579851 : Int) * (10590252259855530463078645760000 : Int) = (-2536769569737607163334054425823 : Int) * 356375797868763245000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P06LogValue.lo) - (1 : Rat))) = N3.frac (-2536769569737607163334054425823) (10590252259855530463078645760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (80996312094000000 : Int) * (269794222327 : Int) * (612248958772897854896734208 : Int) = (170721383068404022833890625 : Int) * 71275159573752649 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G005082Y * q11EdgeS005G005082P06AtanValue.lo) = N3.frac (170721383068404022833890625) (612248958772897854896734208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10590252259855530463078645760000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (391839333614654627133909893120000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-2536769569737607163334054425823 : Int) * 612248958772897854896734208 + (170721383068404022833890625 : Int) * 10590252259855530463078645760000) * (391839333614654627133909893120000 : Int) = (15401211083487109570329986244549 : Int) * 10590252259855530463078645760000 * 612248958772897854896734208 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P06AtanValue.lo)) = N3.frac (15401211083487109570329986244549) (391839333614654627133909893120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((348034097317 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1850989158235 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1850989158235) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (156735733445861850853563957248000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (101416557291348515601 : Int) * (-1850989158235 : Int) * (156735733445861850853563957248000 : Int) = (-37544189602360968108062351024847 : Int) * 356375797868763245000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P06LogValue.hi) - (1 : Rat))) = N3.frac (-37544189602360968108062351024847) (156735733445861850853563957248000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (80996312094000000 : Int) * (269794222329 : Int) * (612248958772897854896734208 : Int) = (170721383069669590210359375 : Int) * 71275159573752649 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G005082Y * q11EdgeS005G005082P06AtanValue.hi) = N3.frac (170721383069669590210359375) (612248958772897854896734208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (156735733445861850853563957248000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (156735733445861850853563957248000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-37544189602360968108062351024847 : Int) * 612248958772897854896734208 + (170721383069669590210359375 : Int) * 156735733445861850853563957248000) * (156735733445861850853563957248000 : Int) = (6160484463474446985789648975153 : Int) * 156735733445861850853563957248000 * 612248958772897854896734208 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P06AtanValue.hi)) = N3.frac (6160484463474446985789648975153) (156735733445861850853563957248000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (391839333614654627133909893120000 : Nat) := by decide +kernel
  have hInt79 : (43216209337 : Int) * 391839333614654627133909893120000 ≤ (15401211083487109570329986244549 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (15401211083487109570329986244549 : Int) * 1099511627776 < ((43216209337 : Int)+1) * 391839333614654627133909893120000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P06AtanValue.lo))) = N3.frac (43216209337) 1099511627776 := root129_rdn_cert (43216209337 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (156735733445861850853563957248000 : Nat) := by decide +kernel
  have hInt83 : ((43216209549 : Int)-1) * 156735733445861850853563957248000 < (6160484463474446985789648975153 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (6160484463474446985789648975153 : Int) * 1099511627776 ≤ (43216209549 : Int) * 156735733445861850853563957248000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P06AtanValue.hi))) = N3.frac (43216209549) 1099511627776 := root129_rup_cert (43216209549 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G005082P06.g.lo = N3.frac (43216209337) (1099511627776) := by simp only [q11EdgeS005G005082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (43216209337 : Int) * 1099511627776 = (43216209337 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P06AtanValue.lo))) = q11EdgeS005G005082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G005082P06.g.hi = N3.frac (43216209549) (1099511627776) := by simp only [q11EdgeS005G005082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (43216209549 : Int) * 1099511627776 = (43216209549 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P06AtanValue.hi))) = q11EdgeS005G005082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G005082P06.l.lo = N3.frac (174017047925) (1099511627776) := by simp only [q11EdgeS005G005082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (174017047925 : Int) * 1099511627776 = (174017047925 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P06LogValue.lo) = q11EdgeS005G005082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G005082P06.l.hi = N3.frac (348034097317) (2199023255552) := by simp only [q11EdgeS005G005082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (348034097317 : Int) * 2199023255552 = (348034097317 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P06LogValue.hi) = q11EdgeS005G005082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G005082P06.a.lo = N3.frac (269794222327) (1099511627776) := by simp only [q11EdgeS005G005082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (269794222327 : Int) * 1099511627776 = (269794222327 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G005082P06AtanValue.lo = q11EdgeS005G005082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G005082P06.a.hi = N3.frac (269794222329) (1099511627776) := by simp only [q11EdgeS005G005082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (269794222329 : Int) * 1099511627776 = (269794222329 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G005082P06AtanValue.hi = q11EdgeS005G005082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G005082P06_exact : edge (q11EdgeS005G005082X - pinnedEdge 6) q11EdgeS005G005082Y = q11EdgeS005G005082P06 := by
  rw [q11EdgeS005G005082P06U_exact]
  exact q11EdgeS005G005082P06AtU_exact

end Li2Lean.P0.Q11Data
end
