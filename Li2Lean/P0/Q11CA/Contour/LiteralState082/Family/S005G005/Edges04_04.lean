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

def q11EdgeS005G005082P04U : Rat := ((190510506758539326851 : Rat) / 356375797868763245000)
def q11EdgeS005G005082P04LogArgument : Rat := ((200304317506111725154848703591568209576201 : Rat) / 127003709306597597437112105862930025000000)
def q11EdgeS005G005082P04AtanArgument : Rat := ((190510506758539326851 : Rat) / 404981560470000000000)
theorem q11EdgeS005G005082P04U_exact : q11EdgeS005G005082X - pinnedEdge 4 = q11EdgeS005G005082P04U := by
  have hBridge1 : q11EdgeS005G005082X = N3.frac (457792355160111760601) (356375797868763245000) := by simp only [q11EdgeS005G005082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((457792355160111760601 : Int) * 32 - (24 : Int) * 356375797868763245000) * (356375797868763245000 : Int) = (190510506758539326851 : Int) * 356375797868763245000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G005082X - pinnedEdge 4) = N3.frac (190510506758539326851) (356375797868763245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G005082P04U = N3.frac (190510506758539326851) (356375797868763245000) := by simp only [q11EdgeS005G005082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (190510506758539326851 : Int) * 356375797868763245000 = (190510506758539326851 : Int) * 356375797868763245000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G005082X - pinnedEdge 4) = q11EdgeS005G005082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G005082P04LogArgument_exact : q11EdgeS005G005082P04U ^ 2 + q11EdgeS005G005082Y ^ 2 = q11EdgeS005G005082P04LogArgument := by
  have hBridge1 : q11EdgeS005G005082P04U = N3.frac (190510506758539326851) (356375797868763245000) := by simp only [q11EdgeS005G005082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (190510506758539326851 : Int) * (190510506758539326851 : Int) * (127003709306597597437112105862930025000000 : Int) = (36294253185395458533948703591568209576201 : Int) * 356375797868763245000 * 356375797868763245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P04U * q11EdgeS005G005082P04U) = N3.frac (36294253185395458533948703591568209576201) (127003709306597597437112105862930025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P04U ^ 2) = (q11EdgeS005G005082P04U * q11EdgeS005G005082P04U) := pow_two q11EdgeS005G005082P04U
  have hBridge8 : (q11EdgeS005G005082P04U ^ 2) = N3.frac (36294253185395458533948703591568209576201) (127003709306597597437112105862930025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((36294253185395458533948703591568209576201 : Int) * 5080148372263903897484484234517201 + (6560402572828650664836000000000000 : Int) * 127003709306597597437112105862930025000000) * (127003709306597597437112105862930025000000 : Int) = (200304317506111725154848703591568209576201 : Int) * 127003709306597597437112105862930025000000 * 5080148372263903897484484234517201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G005082P04U ^ 2) + (q11EdgeS005G005082Y ^ 2)) = N3.frac (200304317506111725154848703591568209576201) (127003709306597597437112105862930025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G005082P04LogArgument = N3.frac (200304317506111725154848703591568209576201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (200304317506111725154848703591568209576201 : Int) * 127003709306597597437112105862930025000000 = (200304317506111725154848703591568209576201 : Int) * 127003709306597597437112105862930025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G005082P04U ^ 2) + (q11EdgeS005G005082Y ^ 2)) = q11EdgeS005G005082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G005082P04AtanArgument_exact : q11EdgeS005G005082P04U / q11EdgeS005G005082Y = q11EdgeS005G005082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G005082P04U = N3.frac (190510506758539326851) (356375797868763245000) := by simp only [q11EdgeS005G005082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082Y = N3.frac (80996312094000000) (71275159573752649) := by simp only [q11EdgeS005G005082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (80996312094000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (190510506758539326851 : Int) * 71275159573752649 * (404981560470000000000 : Int) = (190510506758539326851 : Int) * 356375797868763245000 * (80996312094000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P04U / q11EdgeS005G005082Y) = N3.frac (190510506758539326851) (404981560470000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G005082P04AtanArgument = N3.frac (190510506758539326851) (404981560470000000000) := by simp only [q11EdgeS005G005082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (190510506758539326851 : Int) * 404981560470000000000 = (190510506758539326851 : Int) * 404981560470000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G005082P04U / q11EdgeS005G005082Y) = q11EdgeS005G005082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G005082P04LogK : Int := 1
def q11EdgeS005G005082P04LogDown : Rat := ((867049188539 : Rat) / 1099511627776)
def q11EdgeS005G005082P04LogUp : Rat := ((216762297135 : Rat) / 274877906944)
def q11EdgeS005G005082P04LogY : Rat := ((-232462439237 : Rat) / 1966560816315)
theorem q11EdgeS005G005082P04LogK_exact : logRed q11EdgeS005G005082P04LogArgument = q11EdgeS005G005082P04LogK := by
  have hBridge1 : q11EdgeS005G005082P04LogArgument = N3.frac (200304317506111725154848703591568209576201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (127003709306597597437112105862930025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (25854200579266007862520245755407093863801 : Int) * 200304317506111725154848703591568209576201 + (-40776037408436323867188568756109232884153 : Int) * 127003709306597597437112105862930025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G005082P04LogArgument.num = (200304317506111725154848703591568209576201 : Int) ∧ q11EdgeS005G005082P04LogArgument.den = (127003709306597597437112105862930025000000 : Nat) := N3.canonical hInt2 (25854200579266007862520245755407093863801) (-40776037408436323867188568756109232884153) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 200304317506111725154848703591568209576201 := by decide +kernel
  have hInt6 : (200304317506111725154848703591568209576201 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 200304317506111725154848703591568209576201 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (200304317506111725154848703591568209576201 : Int) * 1 * (254007418613195194874224211725860050000000 : Int) = (200304317506111725154848703591568209576201 : Int) * 127003709306597597437112105862930025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082P04LogArgument / pow2z (1 : Int)) = N3.frac (200304317506111725154848703591568209576201) (254007418613195194874224211725860050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (200304317506111725154848703591568209576201 : Int) * 3 ≤ (4 : Int) * 254007418613195194874224211725860050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G005082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (254007418613195194874224211725860050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 254007418613195194874224211725860050000000 ≤ (200304317506111725154848703591568209576201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G005082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G005082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G005082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 200304317506111725154848703591568209576201 : Int) - (Nat.log2 127003709306597597437112105862930025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G005082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G005082P04LogDown_exact : rdn (q11EdgeS005G005082P04LogArgument / pow2z q11EdgeS005G005082P04LogK) = q11EdgeS005G005082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G005082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G005082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G005082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P04LogArgument = N3.frac (200304317506111725154848703591568209576201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (254007418613195194874224211725860050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (200304317506111725154848703591568209576201 : Int) * 1 * (254007418613195194874224211725860050000000 : Int) = (200304317506111725154848703591568209576201 : Int) * 127003709306597597437112105862930025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P04LogArgument / pow2z q11EdgeS005G005082P04LogK) = N3.frac (200304317506111725154848703591568209576201) (254007418613195194874224211725860050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (254007418613195194874224211725860050000000 : Nat) := by decide +kernel
  have hInt17 : (867049188539 : Int) * 254007418613195194874224211725860050000000 ≤ (200304317506111725154848703591568209576201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (200304317506111725154848703591568209576201 : Int) * 1099511627776 < ((867049188539 : Int)+1) * 254007418613195194874224211725860050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G005082P04LogArgument / pow2z q11EdgeS005G005082P04LogK)) = N3.frac (867049188539) 1099511627776 := root129_rdn_cert (867049188539 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G005082P04LogDown = N3.frac (867049188539) (1099511627776) := by simp only [q11EdgeS005G005082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (867049188539 : Int) * 1099511627776 = (867049188539 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G005082P04LogArgument / pow2z q11EdgeS005G005082P04LogK)) = q11EdgeS005G005082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G005082P04LogUp_exact : rup (q11EdgeS005G005082P04LogArgument / pow2z q11EdgeS005G005082P04LogK) = q11EdgeS005G005082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G005082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G005082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G005082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P04LogArgument = N3.frac (200304317506111725154848703591568209576201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (254007418613195194874224211725860050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (200304317506111725154848703591568209576201 : Int) * 1 * (254007418613195194874224211725860050000000 : Int) = (200304317506111725154848703591568209576201 : Int) * 127003709306597597437112105862930025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P04LogArgument / pow2z q11EdgeS005G005082P04LogK) = N3.frac (200304317506111725154848703591568209576201) (254007418613195194874224211725860050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (254007418613195194874224211725860050000000 : Nat) := by decide +kernel
  have hInt17 : ((867049188540 : Int)-1) * 254007418613195194874224211725860050000000 < (200304317506111725154848703591568209576201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (200304317506111725154848703591568209576201 : Int) * 1099511627776 ≤ (867049188540 : Int) * 254007418613195194874224211725860050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G005082P04LogArgument / pow2z q11EdgeS005G005082P04LogK)) = N3.frac (867049188540) 1099511627776 := root129_rup_cert (867049188540 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G005082P04LogUp = N3.frac (216762297135) (274877906944) := by simp only [q11EdgeS005G005082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (867049188540 : Int) * 274877906944 = (216762297135 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G005082P04LogArgument / pow2z q11EdgeS005G005082P04LogK)) = q11EdgeS005G005082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G005082P04LogY_exact : logCoordinate q11EdgeS005G005082P04LogDown = q11EdgeS005G005082P04LogY := by
  have hBridge1 : q11EdgeS005G005082P04LogDown = N3.frac (867049188539) (1099511627776) := by simp only [q11EdgeS005G005082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((867049188539 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-232462439237 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G005082P04LogDown - (1 : Rat)) = N3.frac (-232462439237) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((867049188539 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1966560816315 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G005082P04LogDown + (1 : Rat)) = N3.frac (1966560816315) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1966560816315 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1966560816315 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-232462439237 : Int) * 1099511627776 * (1966560816315 : Int) = (-232462439237 : Int) * 1099511627776 * (1966560816315 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G005082P04LogDown - (1 : Rat)) / (q11EdgeS005G005082P04LogDown + (1 : Rat))) = N3.frac (-232462439237) (1966560816315) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G005082P04LogDown = ((q11EdgeS005G005082P04LogDown - (1 : Rat)) / (q11EdgeS005G005082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G005082P04LogDown = N3.frac (-232462439237) (1966560816315) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G005082P04LogY = N3.frac (-232462439237) (1966560816315) := by simp only [q11EdgeS005G005082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1966560816315 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1966560816315 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-232462439237 : Int) * 1966560816315 = (-232462439237 : Int) * 1966560816315 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G005082P04LogDown = q11EdgeS005G005082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G005082P04LogH0 : Rat := ((1062329276028405597857315954683589467311177079392903561601518160061146350768281007123903752084217682801063054570775237031236 : Rat) / 1057362714073671383272781703928853054159504144969203846001534963973063248480663812493303856171697605680824846717659873046875)
def q11EdgeS005G005082P04LogH1 : Rat := ((91907356807550828841104111398077481477091925033130638336188778284665669194356168364870701188796369 : Rat) / 273406747549163561072655441374643448619042106260799673958110601030453693834186714954831467444921875)
def q11EdgeS005G005082P04LogH2 : Rat := ((14281858516875400451291621895540137670221540489737886844041543316084486176 : Rat) / 70695938688267181808596779016546726303415421211211479443807503979315796875)
def q11EdgeS005G005082P04LogH3 : Rat := ((18481086175972719029335290644505437760506070461903 : Rat) / 127961034402838237788011774516528194109103762583125)
def q11EdgeS005G005082P04LogH4 : Rat := ((531201542689195729953716 : Rat) / 4726775098546745652441275)
def q11EdgeS005G005082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G005082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G005082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G005082P04LogP1 : Rat := ((54038785656015917142169 : Rat) / 3867361444265519170179225)
def q11EdgeS005G005082P04LogP2 : Rat := ((2920190355176831636403853593211142828158024561 : Rat) / 14956484540591482338858519099334464246518621600625)
def q11EdgeS005G005082P04LogP3 : Rat := ((157803540678165795861871463210233981095175733801893253029335630812809 : Rat) / 57842131654036785116124637377174594248248980990991210454024321437622015625)
def q11EdgeS005G005082P04LogP4 : Rat := ((8527511710467790103202069723087810209976078961985870237919804467366764435430968777879242721 : Rat) / 223696429812952004513990815670162821597398086940654278692999582661280294955243675872134837000390625)
def q11EdgeS005G005082P04LogP5 : Rat := ((460816377501134574495178093202077368929223123050868492878505135972609985447025731882828959402540114064704215401849 : Rat) / 865114947878458404495912303214516135221412482247530419455801334159779021484179482949066791413207131920674874587176259765625)
def q11EdgeS005G005082P04LogP6 : Rat := ((24901957450565527047750182516074890704609194379072179179053624347339076020750575577161068773655971310481062571435465390539428829998470481 : Rat) / 3345712194282924234775579260031852573159267575783652471269575205507759384605926555615754224461394968937984056834671030608430689097059809687744140625)
theorem q11EdgeS005G005082P04LogH6_exact : hsum (q11EdgeS005G005082P04LogY ^ 2) 6 0 = q11EdgeS005G005082P04LogH6 := by
  have hBridge1 : q11EdgeS005G005082P04LogY = N3.frac (-232462439237) (1966560816315) := by simp only [q11EdgeS005G005082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1966560816315 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1966560816315 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3867361444265519170179225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-232462439237 : Int) * (-232462439237 : Int) * (3867361444265519170179225 : Int) = (54038785656015917142169 : Int) * 1966560816315 * 1966560816315 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogY) = N3.frac (54038785656015917142169) (3867361444265519170179225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P04LogY ^ 2) = (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogY) := pow_two q11EdgeS005G005082P04LogY
  have hBridge8 : (q11EdgeS005G005082P04LogY ^ 2) = N3.frac (54038785656015917142169) (3867361444265519170179225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G005082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G005082P04LogH5_exact : hsum (q11EdgeS005G005082P04LogY ^ 2) 5 1 = q11EdgeS005G005082P04LogH5 := by
  have hBridge1 : q11EdgeS005G005082P04LogY = N3.frac (-232462439237) (1966560816315) := by simp only [q11EdgeS005G005082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1966560816315 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1966560816315 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3867361444265519170179225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-232462439237 : Int) * (-232462439237 : Int) * (3867361444265519170179225 : Int) = (54038785656015917142169 : Int) * 1966560816315 * 1966560816315 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogY) = N3.frac (54038785656015917142169) (3867361444265519170179225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P04LogY ^ 2) = (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogY) := pow_two q11EdgeS005G005082P04LogY
  have hBridge8 : (q11EdgeS005G005082P04LogY ^ 2) = N3.frac (54038785656015917142169) (3867361444265519170179225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3867361444265519170179225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (54038785656015917142169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3867361444265519170179225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P04LogY ^ 2) * q11EdgeS005G005082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G005082P04LogY ^ 2) * q11EdgeS005G005082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G005082P04LogY ^ 2) * q11EdgeS005G005082P04LogH6)) = q11EdgeS005G005082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P04LogY ^ 2) 5 0 q11EdgeS005G005082P04LogH6 q11EdgeS005G005082P04LogH5 q11EdgeS005G005082P04LogH6_exact hBridge32
theorem q11EdgeS005G005082P04LogH4_exact : hsum (q11EdgeS005G005082P04LogY ^ 2) 4 2 = q11EdgeS005G005082P04LogH4 := by
  have hBridge1 : q11EdgeS005G005082P04LogY = N3.frac (-232462439237) (1966560816315) := by simp only [q11EdgeS005G005082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1966560816315 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1966560816315 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3867361444265519170179225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-232462439237 : Int) * (-232462439237 : Int) * (3867361444265519170179225 : Int) = (54038785656015917142169 : Int) * 1966560816315 * 1966560816315 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogY) = N3.frac (54038785656015917142169) (3867361444265519170179225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P04LogY ^ 2) = (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogY) := pow_two q11EdgeS005G005082P04LogY
  have hBridge8 : (q11EdgeS005G005082P04LogY ^ 2) = N3.frac (54038785656015917142169) (3867361444265519170179225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P04LogH4 = N3.frac (531201542689195729953716) (4726775098546745652441275) := by simp only [q11EdgeS005G005082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3867361444265519170179225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (42540975886920710871971475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (54038785656015917142169 : Int) * (1 : Int) * (42540975886920710871971475 : Int) = (54038785656015917142169 : Int) * 3867361444265519170179225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P04LogY ^ 2) * q11EdgeS005G005082P04LogH5) = N3.frac (54038785656015917142169) (42540975886920710871971475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (42540975886920710871971475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4726775098546745652441275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 42540975886920710871971475 + (54038785656015917142169 : Int) * 9) * (4726775098546745652441275 : Int) = (531201542689195729953716 : Int) * 9 * 42540975886920710871971475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G005082P04LogY ^ 2) * q11EdgeS005G005082P04LogH5)) = N3.frac (531201542689195729953716) (4726775098546745652441275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4726775098546745652441275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4726775098546745652441275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (531201542689195729953716 : Int) * 4726775098546745652441275 = (531201542689195729953716 : Int) * 4726775098546745652441275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G005082P04LogY ^ 2) * q11EdgeS005G005082P04LogH5)) = q11EdgeS005G005082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P04LogY ^ 2) 4 1 q11EdgeS005G005082P04LogH5 q11EdgeS005G005082P04LogH4 q11EdgeS005G005082P04LogH5_exact hBridge32
theorem q11EdgeS005G005082P04LogH3_exact : hsum (q11EdgeS005G005082P04LogY ^ 2) 3 3 = q11EdgeS005G005082P04LogH3 := by
  have hBridge1 : q11EdgeS005G005082P04LogY = N3.frac (-232462439237) (1966560816315) := by simp only [q11EdgeS005G005082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1966560816315 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1966560816315 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3867361444265519170179225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-232462439237 : Int) * (-232462439237 : Int) * (3867361444265519170179225 : Int) = (54038785656015917142169 : Int) * 1966560816315 * 1966560816315 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogY) = N3.frac (54038785656015917142169) (3867361444265519170179225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P04LogY ^ 2) = (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogY) := pow_two q11EdgeS005G005082P04LogY
  have hBridge8 : (q11EdgeS005G005082P04LogY ^ 2) = N3.frac (54038785656015917142169) (3867361444265519170179225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P04LogH3 = N3.frac (18481086175972719029335290644505437760506070461903) (127961034402838237788011774516528194109103762583125) := by simp only [q11EdgeS005G005082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P04LogH4 = N3.frac (531201542689195729953716) (4726775098546745652441275) := by simp only [q11EdgeS005G005082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3867361444265519170179225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4726775098546745652441275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (18280147771834033969715967788075456301300537511875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (54038785656015917142169 : Int) * (531201542689195729953716 : Int) * (18280147771834033969715967788075456301300537511875 : Int) = (28705486305526437088474693775711637029361850004 : Int) * 3867361444265519170179225 * 4726775098546745652441275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P04LogY ^ 2) * q11EdgeS005G005082P04LogH4) = N3.frac (28705486305526437088474693775711637029361850004) (18280147771834033969715967788075456301300537511875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18280147771834033969715967788075456301300537511875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (127961034402838237788011774516528194109103762583125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 18280147771834033969715967788075456301300537511875 + (28705486305526437088474693775711637029361850004 : Int) * 7) * (127961034402838237788011774516528194109103762583125 : Int) = (18481086175972719029335290644505437760506070461903 : Int) * 7 * 18280147771834033969715967788075456301300537511875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G005082P04LogY ^ 2) * q11EdgeS005G005082P04LogH4)) = N3.frac (18481086175972719029335290644505437760506070461903) (127961034402838237788011774516528194109103762583125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (127961034402838237788011774516528194109103762583125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (127961034402838237788011774516528194109103762583125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (18481086175972719029335290644505437760506070461903 : Int) * 127961034402838237788011774516528194109103762583125 = (18481086175972719029335290644505437760506070461903 : Int) * 127961034402838237788011774516528194109103762583125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G005082P04LogY ^ 2) * q11EdgeS005G005082P04LogH4)) = q11EdgeS005G005082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P04LogY ^ 2) 3 2 q11EdgeS005G005082P04LogH4 q11EdgeS005G005082P04LogH3 q11EdgeS005G005082P04LogH4_exact hBridge32
theorem q11EdgeS005G005082P04LogH2_exact : hsum (q11EdgeS005G005082P04LogY ^ 2) 2 4 = q11EdgeS005G005082P04LogH2 := by
  have hBridge1 : q11EdgeS005G005082P04LogY = N3.frac (-232462439237) (1966560816315) := by simp only [q11EdgeS005G005082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1966560816315 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1966560816315 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3867361444265519170179225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-232462439237 : Int) * (-232462439237 : Int) * (3867361444265519170179225 : Int) = (54038785656015917142169 : Int) * 1966560816315 * 1966560816315 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogY) = N3.frac (54038785656015917142169) (3867361444265519170179225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P04LogY ^ 2) = (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogY) := pow_two q11EdgeS005G005082P04LogY
  have hBridge8 : (q11EdgeS005G005082P04LogY ^ 2) = N3.frac (54038785656015917142169) (3867361444265519170179225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P04LogH2 = N3.frac (14281858516875400451291621895540137670221540489737886844041543316084486176) (70695938688267181808596779016546726303415421211211479443807503979315796875) := by simp only [q11EdgeS005G005082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P04LogH3 = N3.frac (18481086175972719029335290644505437760506070461903) (127961034402838237788011774516528194109103762583125) := by simp only [q11EdgeS005G005082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3867361444265519170179225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (127961034402838237788011774516528194109103762583125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (70695938688267181808596779016546726303415421211211479443807503979315796875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (54038785656015917142169 : Int) * (18481086175972719029335290644505437760506070461903 : Int) * (70695938688267181808596779016546726303415421211211479443807503979315796875 : Int) = (142670779221964089572266092230792409538456247495590955280042520221326801 : Int) * 3867361444265519170179225 * 127961034402838237788011774516528194109103762583125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P04LogY ^ 2) * q11EdgeS005G005082P04LogH3) = N3.frac (142670779221964089572266092230792409538456247495590955280042520221326801) (70695938688267181808596779016546726303415421211211479443807503979315796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (70695938688267181808596779016546726303415421211211479443807503979315796875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (70695938688267181808596779016546726303415421211211479443807503979315796875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 70695938688267181808596779016546726303415421211211479443807503979315796875 + (142670779221964089572266092230792409538456247495590955280042520221326801 : Int) * 5) * (70695938688267181808596779016546726303415421211211479443807503979315796875 : Int) = (14281858516875400451291621895540137670221540489737886844041543316084486176 : Int) * 5 * 70695938688267181808596779016546726303415421211211479443807503979315796875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G005082P04LogY ^ 2) * q11EdgeS005G005082P04LogH3)) = N3.frac (14281858516875400451291621895540137670221540489737886844041543316084486176) (70695938688267181808596779016546726303415421211211479443807503979315796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70695938688267181808596779016546726303415421211211479443807503979315796875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (70695938688267181808596779016546726303415421211211479443807503979315796875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (14281858516875400451291621895540137670221540489737886844041543316084486176 : Int) * 70695938688267181808596779016546726303415421211211479443807503979315796875 = (14281858516875400451291621895540137670221540489737886844041543316084486176 : Int) * 70695938688267181808596779016546726303415421211211479443807503979315796875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G005082P04LogY ^ 2) * q11EdgeS005G005082P04LogH3)) = q11EdgeS005G005082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P04LogY ^ 2) 2 3 q11EdgeS005G005082P04LogH3 q11EdgeS005G005082P04LogH2 q11EdgeS005G005082P04LogH3_exact hBridge32
theorem q11EdgeS005G005082P04LogH1_exact : hsum (q11EdgeS005G005082P04LogY ^ 2) 1 5 = q11EdgeS005G005082P04LogH1 := by
  have hBridge1 : q11EdgeS005G005082P04LogY = N3.frac (-232462439237) (1966560816315) := by simp only [q11EdgeS005G005082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1966560816315 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1966560816315 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3867361444265519170179225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-232462439237 : Int) * (-232462439237 : Int) * (3867361444265519170179225 : Int) = (54038785656015917142169 : Int) * 1966560816315 * 1966560816315 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogY) = N3.frac (54038785656015917142169) (3867361444265519170179225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P04LogY ^ 2) = (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogY) := pow_two q11EdgeS005G005082P04LogY
  have hBridge8 : (q11EdgeS005G005082P04LogY ^ 2) = N3.frac (54038785656015917142169) (3867361444265519170179225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P04LogH1 = N3.frac (91907356807550828841104111398077481477091925033130638336188778284665669194356168364870701188796369) (273406747549163561072655441374643448619042106260799673958110601030453693834186714954831467444921875) := by simp only [q11EdgeS005G005082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P04LogH2 = N3.frac (14281858516875400451291621895540137670221540489737886844041543316084486176) (70695938688267181808596779016546726303415421211211479443807503979315796875) := by simp only [q11EdgeS005G005082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3867361444265519170179225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (70695938688267181808596779016546726303415421211211479443807503979315796875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (273406747549163561072655441374643448619042106260799673958110601030453693834186714954831467444921875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (54038785656015917142169 : Int) * (14281858516875400451291621895540137670221540489737886844041543316084486176 : Int) * (273406747549163561072655441374643448619042106260799673958110601030453693834186714954831467444921875 : Int) = (771774291162975150218964273196331937411222946197413683485244607847771249627263379926878707155744 : Int) * 3867361444265519170179225 * 70695938688267181808596779016546726303415421211211479443807503979315796875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P04LogY ^ 2) * q11EdgeS005G005082P04LogH2) = N3.frac (771774291162975150218964273196331937411222946197413683485244607847771249627263379926878707155744) (273406747549163561072655441374643448619042106260799673958110601030453693834186714954831467444921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (273406747549163561072655441374643448619042106260799673958110601030453693834186714954831467444921875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (273406747549163561072655441374643448619042106260799673958110601030453693834186714954831467444921875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 273406747549163561072655441374643448619042106260799673958110601030453693834186714954831467444921875 + (771774291162975150218964273196331937411222946197413683485244607847771249627263379926878707155744 : Int) * 3) * (273406747549163561072655441374643448619042106260799673958110601030453693834186714954831467444921875 : Int) = (91907356807550828841104111398077481477091925033130638336188778284665669194356168364870701188796369 : Int) * 3 * 273406747549163561072655441374643448619042106260799673958110601030453693834186714954831467444921875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G005082P04LogY ^ 2) * q11EdgeS005G005082P04LogH2)) = N3.frac (91907356807550828841104111398077481477091925033130638336188778284665669194356168364870701188796369) (273406747549163561072655441374643448619042106260799673958110601030453693834186714954831467444921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (273406747549163561072655441374643448619042106260799673958110601030453693834186714954831467444921875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (273406747549163561072655441374643448619042106260799673958110601030453693834186714954831467444921875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (91907356807550828841104111398077481477091925033130638336188778284665669194356168364870701188796369 : Int) * 273406747549163561072655441374643448619042106260799673958110601030453693834186714954831467444921875 = (91907356807550828841104111398077481477091925033130638336188778284665669194356168364870701188796369 : Int) * 273406747549163561072655441374643448619042106260799673958110601030453693834186714954831467444921875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G005082P04LogY ^ 2) * q11EdgeS005G005082P04LogH2)) = q11EdgeS005G005082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P04LogY ^ 2) 1 4 q11EdgeS005G005082P04LogH2 q11EdgeS005G005082P04LogH1 q11EdgeS005G005082P04LogH2_exact hBridge32
theorem q11EdgeS005G005082P04LogH0_exact : hsum (q11EdgeS005G005082P04LogY ^ 2) 0 6 = q11EdgeS005G005082P04LogH0 := by
  have hBridge1 : q11EdgeS005G005082P04LogY = N3.frac (-232462439237) (1966560816315) := by simp only [q11EdgeS005G005082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1966560816315 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1966560816315 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3867361444265519170179225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-232462439237 : Int) * (-232462439237 : Int) * (3867361444265519170179225 : Int) = (54038785656015917142169 : Int) * 1966560816315 * 1966560816315 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogY) = N3.frac (54038785656015917142169) (3867361444265519170179225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P04LogY ^ 2) = (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogY) := pow_two q11EdgeS005G005082P04LogY
  have hBridge8 : (q11EdgeS005G005082P04LogY ^ 2) = N3.frac (54038785656015917142169) (3867361444265519170179225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P04LogH0 = N3.frac (1062329276028405597857315954683589467311177079392903561601518160061146350768281007123903752084217682801063054570775237031236) (1057362714073671383272781703928853054159504144969203846001534963973063248480663812493303856171697605680824846717659873046875) := by simp only [q11EdgeS005G005082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P04LogH1 = N3.frac (91907356807550828841104111398077481477091925033130638336188778284665669194356168364870701188796369) (273406747549163561072655441374643448619042106260799673958110601030453693834186714954831467444921875) := by simp only [q11EdgeS005G005082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3867361444265519170179225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (273406747549163561072655441374643448619042106260799673958110601030453693834186714954831467444921875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1057362714073671383272781703928853054159504144969203846001534963973063248480663812493303856171697605680824846717659873046875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (54038785656015917142169 : Int) * (91907356807550828841104111398077481477091925033130638336188778284665669194356168364870701188796369 : Int) * (1057362714073671383272781703928853054159504144969203846001534963973063248480663812493303856171697605680824846717659873046875 : Int) = (4966561954734214584534250754736413151672934423699715599983196088083102287617194630599895912520077120238207853115363984361 : Int) * 3867361444265519170179225 * 273406747549163561072655441374643448619042106260799673958110601030453693834186714954831467444921875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P04LogY ^ 2) * q11EdgeS005G005082P04LogH1) = N3.frac (4966561954734214584534250754736413151672934423699715599983196088083102287617194630599895912520077120238207853115363984361) (1057362714073671383272781703928853054159504144969203846001534963973063248480663812493303856171697605680824846717659873046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1057362714073671383272781703928853054159504144969203846001534963973063248480663812493303856171697605680824846717659873046875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1057362714073671383272781703928853054159504144969203846001534963973063248480663812493303856171697605680824846717659873046875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1057362714073671383272781703928853054159504144969203846001534963973063248480663812493303856171697605680824846717659873046875 + (4966561954734214584534250754736413151672934423699715599983196088083102287617194630599895912520077120238207853115363984361 : Int) * 1) * (1057362714073671383272781703928853054159504144969203846001534963973063248480663812493303856171697605680824846717659873046875 : Int) = (1062329276028405597857315954683589467311177079392903561601518160061146350768281007123903752084217682801063054570775237031236 : Int) * 1 * 1057362714073671383272781703928853054159504144969203846001534963973063248480663812493303856171697605680824846717659873046875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G005082P04LogY ^ 2) * q11EdgeS005G005082P04LogH1)) = N3.frac (1062329276028405597857315954683589467311177079392903561601518160061146350768281007123903752084217682801063054570775237031236) (1057362714073671383272781703928853054159504144969203846001534963973063248480663812493303856171697605680824846717659873046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1057362714073671383272781703928853054159504144969203846001534963973063248480663812493303856171697605680824846717659873046875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1057362714073671383272781703928853054159504144969203846001534963973063248480663812493303856171697605680824846717659873046875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1062329276028405597857315954683589467311177079392903561601518160061146350768281007123903752084217682801063054570775237031236 : Int) * 1057362714073671383272781703928853054159504144969203846001534963973063248480663812493303856171697605680824846717659873046875 = (1062329276028405597857315954683589467311177079392903561601518160061146350768281007123903752084217682801063054570775237031236 : Int) * 1057362714073671383272781703928853054159504144969203846001534963973063248480663812493303856171697605680824846717659873046875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G005082P04LogY ^ 2) * q11EdgeS005G005082P04LogH1)) = q11EdgeS005G005082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P04LogY ^ 2) 0 5 q11EdgeS005G005082P04LogH1 q11EdgeS005G005082P04LogH0 q11EdgeS005G005082P04LogH1_exact hBridge32
theorem q11EdgeS005G005082P04LogP0_exact : (q11EdgeS005G005082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G005082P04LogP0 := by
  have hBridge1 : q11EdgeS005G005082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G005082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G005082P04LogP1_exact : (q11EdgeS005G005082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G005082P04LogP1 := by
  have hBridge1 : q11EdgeS005G005082P04LogP1 = N3.frac (54038785656015917142169) (3867361444265519170179225) := by simp only [q11EdgeS005G005082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P04LogY = N3.frac (-232462439237) (1966560816315) := by simp only [q11EdgeS005G005082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1966560816315 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1966560816315 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3867361444265519170179225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-232462439237 : Int) * (-232462439237 : Int) * (3867361444265519170179225 : Int) = (54038785656015917142169 : Int) * 1966560816315 * 1966560816315 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogY) = N3.frac (54038785656015917142169) (3867361444265519170179225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P04LogY ^ 2) = (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogY) := pow_two q11EdgeS005G005082P04LogY
  have hBridge10 : (q11EdgeS005G005082P04LogY ^ 2) = N3.frac (54038785656015917142169) (3867361444265519170179225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3867361444265519170179225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3867361444265519170179225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (54038785656015917142169 : Int) * (3867361444265519170179225 : Int) = (54038785656015917142169 : Int) * 1 * 3867361444265519170179225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P04LogP0 * (q11EdgeS005G005082P04LogY ^ 2)) = N3.frac (54038785656015917142169) (3867361444265519170179225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3867361444265519170179225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3867361444265519170179225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (54038785656015917142169 : Int) * 3867361444265519170179225 = (54038785656015917142169 : Int) * 3867361444265519170179225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P04LogP0 * (q11EdgeS005G005082P04LogY ^ 2)) = q11EdgeS005G005082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P04LogY ^ 2) 0 q11EdgeS005G005082P04LogP0 q11EdgeS005G005082P04LogP1 q11EdgeS005G005082P04LogP0_exact hBridge19
theorem q11EdgeS005G005082P04LogP2_exact : (q11EdgeS005G005082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G005082P04LogP2 := by
  have hBridge1 : q11EdgeS005G005082P04LogP2 = N3.frac (2920190355176831636403853593211142828158024561) (14956484540591482338858519099334464246518621600625) := by simp only [q11EdgeS005G005082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P04LogP1 = N3.frac (54038785656015917142169) (3867361444265519170179225) := by simp only [q11EdgeS005G005082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P04LogY = N3.frac (-232462439237) (1966560816315) := by simp only [q11EdgeS005G005082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1966560816315 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1966560816315 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3867361444265519170179225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-232462439237 : Int) * (-232462439237 : Int) * (3867361444265519170179225 : Int) = (54038785656015917142169 : Int) * 1966560816315 * 1966560816315 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogY) = N3.frac (54038785656015917142169) (3867361444265519170179225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P04LogY ^ 2) = (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogY) := pow_two q11EdgeS005G005082P04LogY
  have hBridge10 : (q11EdgeS005G005082P04LogY ^ 2) = N3.frac (54038785656015917142169) (3867361444265519170179225) := hBridge9.trans hBridge8
  have hInt11 : (3867361444265519170179225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3867361444265519170179225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14956484540591482338858519099334464246518621600625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (54038785656015917142169 : Int) * (54038785656015917142169 : Int) * (14956484540591482338858519099334464246518621600625 : Int) = (2920190355176831636403853593211142828158024561 : Int) * 3867361444265519170179225 * 3867361444265519170179225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P04LogP1 * (q11EdgeS005G005082P04LogY ^ 2)) = N3.frac (2920190355176831636403853593211142828158024561) (14956484540591482338858519099334464246518621600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14956484540591482338858519099334464246518621600625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (14956484540591482338858519099334464246518621600625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2920190355176831636403853593211142828158024561 : Int) * 14956484540591482338858519099334464246518621600625 = (2920190355176831636403853593211142828158024561 : Int) * 14956484540591482338858519099334464246518621600625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P04LogP1 * (q11EdgeS005G005082P04LogY ^ 2)) = q11EdgeS005G005082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P04LogY ^ 2) 1 q11EdgeS005G005082P04LogP1 q11EdgeS005G005082P04LogP2 q11EdgeS005G005082P04LogP1_exact hBridge19
theorem q11EdgeS005G005082P04LogP3_exact : (q11EdgeS005G005082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G005082P04LogP3 := by
  have hBridge1 : q11EdgeS005G005082P04LogP3 = N3.frac (157803540678165795861871463210233981095175733801893253029335630812809) (57842131654036785116124637377174594248248980990991210454024321437622015625) := by simp only [q11EdgeS005G005082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P04LogP2 = N3.frac (2920190355176831636403853593211142828158024561) (14956484540591482338858519099334464246518621600625) := by simp only [q11EdgeS005G005082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P04LogY = N3.frac (-232462439237) (1966560816315) := by simp only [q11EdgeS005G005082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1966560816315 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1966560816315 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3867361444265519170179225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-232462439237 : Int) * (-232462439237 : Int) * (3867361444265519170179225 : Int) = (54038785656015917142169 : Int) * 1966560816315 * 1966560816315 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogY) = N3.frac (54038785656015917142169) (3867361444265519170179225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P04LogY ^ 2) = (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogY) := pow_two q11EdgeS005G005082P04LogY
  have hBridge10 : (q11EdgeS005G005082P04LogY ^ 2) = N3.frac (54038785656015917142169) (3867361444265519170179225) := hBridge9.trans hBridge8
  have hInt11 : (14956484540591482338858519099334464246518621600625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3867361444265519170179225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (57842131654036785116124637377174594248248980990991210454024321437622015625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2920190355176831636403853593211142828158024561 : Int) * (54038785656015917142169 : Int) * (57842131654036785116124637377174594248248980990991210454024321437622015625 : Int) = (157803540678165795861871463210233981095175733801893253029335630812809 : Int) * 14956484540591482338858519099334464246518621600625 * 3867361444265519170179225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P04LogP2 * (q11EdgeS005G005082P04LogY ^ 2)) = N3.frac (157803540678165795861871463210233981095175733801893253029335630812809) (57842131654036785116124637377174594248248980990991210454024321437622015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57842131654036785116124637377174594248248980990991210454024321437622015625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (57842131654036785116124637377174594248248980990991210454024321437622015625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (157803540678165795861871463210233981095175733801893253029335630812809 : Int) * 57842131654036785116124637377174594248248980990991210454024321437622015625 = (157803540678165795861871463210233981095175733801893253029335630812809 : Int) * 57842131654036785116124637377174594248248980990991210454024321437622015625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P04LogP2 * (q11EdgeS005G005082P04LogY ^ 2)) = q11EdgeS005G005082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P04LogY ^ 2) 2 q11EdgeS005G005082P04LogP2 q11EdgeS005G005082P04LogP3 q11EdgeS005G005082P04LogP2_exact hBridge19
theorem q11EdgeS005G005082P04LogP4_exact : (q11EdgeS005G005082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G005082P04LogP4 := by
  have hBridge1 : q11EdgeS005G005082P04LogP4 = N3.frac (8527511710467790103202069723087810209976078961985870237919804467366764435430968777879242721) (223696429812952004513990815670162821597398086940654278692999582661280294955243675872134837000390625) := by simp only [q11EdgeS005G005082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P04LogP3 = N3.frac (157803540678165795861871463210233981095175733801893253029335630812809) (57842131654036785116124637377174594248248980990991210454024321437622015625) := by simp only [q11EdgeS005G005082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P04LogY = N3.frac (-232462439237) (1966560816315) := by simp only [q11EdgeS005G005082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1966560816315 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1966560816315 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3867361444265519170179225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-232462439237 : Int) * (-232462439237 : Int) * (3867361444265519170179225 : Int) = (54038785656015917142169 : Int) * 1966560816315 * 1966560816315 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogY) = N3.frac (54038785656015917142169) (3867361444265519170179225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P04LogY ^ 2) = (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogY) := pow_two q11EdgeS005G005082P04LogY
  have hBridge10 : (q11EdgeS005G005082P04LogY ^ 2) = N3.frac (54038785656015917142169) (3867361444265519170179225) := hBridge9.trans hBridge8
  have hInt11 : (57842131654036785116124637377174594248248980990991210454024321437622015625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3867361444265519170179225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (223696429812952004513990815670162821597398086940654278692999582661280294955243675872134837000390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (157803540678165795861871463210233981095175733801893253029335630812809 : Int) * (54038785656015917142169 : Int) * (223696429812952004513990815670162821597398086940654278692999582661280294955243675872134837000390625 : Int) = (8527511710467790103202069723087810209976078961985870237919804467366764435430968777879242721 : Int) * 57842131654036785116124637377174594248248980990991210454024321437622015625 * 3867361444265519170179225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P04LogP3 * (q11EdgeS005G005082P04LogY ^ 2)) = N3.frac (8527511710467790103202069723087810209976078961985870237919804467366764435430968777879242721) (223696429812952004513990815670162821597398086940654278692999582661280294955243675872134837000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (223696429812952004513990815670162821597398086940654278692999582661280294955243675872134837000390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (223696429812952004513990815670162821597398086940654278692999582661280294955243675872134837000390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8527511710467790103202069723087810209976078961985870237919804467366764435430968777879242721 : Int) * 223696429812952004513990815670162821597398086940654278692999582661280294955243675872134837000390625 = (8527511710467790103202069723087810209976078961985870237919804467366764435430968777879242721 : Int) * 223696429812952004513990815670162821597398086940654278692999582661280294955243675872134837000390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P04LogP3 * (q11EdgeS005G005082P04LogY ^ 2)) = q11EdgeS005G005082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P04LogY ^ 2) 3 q11EdgeS005G005082P04LogP3 q11EdgeS005G005082P04LogP4 q11EdgeS005G005082P04LogP3_exact hBridge19
theorem q11EdgeS005G005082P04LogP5_exact : (q11EdgeS005G005082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G005082P04LogP5 := by
  have hBridge1 : q11EdgeS005G005082P04LogP5 = N3.frac (460816377501134574495178093202077368929223123050868492878505135972609985447025731882828959402540114064704215401849) (865114947878458404495912303214516135221412482247530419455801334159779021484179482949066791413207131920674874587176259765625) := by simp only [q11EdgeS005G005082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P04LogP4 = N3.frac (8527511710467790103202069723087810209976078961985870237919804467366764435430968777879242721) (223696429812952004513990815670162821597398086940654278692999582661280294955243675872134837000390625) := by simp only [q11EdgeS005G005082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P04LogY = N3.frac (-232462439237) (1966560816315) := by simp only [q11EdgeS005G005082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1966560816315 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1966560816315 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3867361444265519170179225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-232462439237 : Int) * (-232462439237 : Int) * (3867361444265519170179225 : Int) = (54038785656015917142169 : Int) * 1966560816315 * 1966560816315 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogY) = N3.frac (54038785656015917142169) (3867361444265519170179225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P04LogY ^ 2) = (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogY) := pow_two q11EdgeS005G005082P04LogY
  have hBridge10 : (q11EdgeS005G005082P04LogY ^ 2) = N3.frac (54038785656015917142169) (3867361444265519170179225) := hBridge9.trans hBridge8
  have hInt11 : (223696429812952004513990815670162821597398086940654278692999582661280294955243675872134837000390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3867361444265519170179225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (865114947878458404495912303214516135221412482247530419455801334159779021484179482949066791413207131920674874587176259765625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8527511710467790103202069723087810209976078961985870237919804467366764435430968777879242721 : Int) * (54038785656015917142169 : Int) * (865114947878458404495912303214516135221412482247530419455801334159779021484179482949066791413207131920674874587176259765625 : Int) = (460816377501134574495178093202077368929223123050868492878505135972609985447025731882828959402540114064704215401849 : Int) * 223696429812952004513990815670162821597398086940654278692999582661280294955243675872134837000390625 * 3867361444265519170179225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P04LogP4 * (q11EdgeS005G005082P04LogY ^ 2)) = N3.frac (460816377501134574495178093202077368929223123050868492878505135972609985447025731882828959402540114064704215401849) (865114947878458404495912303214516135221412482247530419455801334159779021484179482949066791413207131920674874587176259765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (865114947878458404495912303214516135221412482247530419455801334159779021484179482949066791413207131920674874587176259765625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (865114947878458404495912303214516135221412482247530419455801334159779021484179482949066791413207131920674874587176259765625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (460816377501134574495178093202077368929223123050868492878505135972609985447025731882828959402540114064704215401849 : Int) * 865114947878458404495912303214516135221412482247530419455801334159779021484179482949066791413207131920674874587176259765625 = (460816377501134574495178093202077368929223123050868492878505135972609985447025731882828959402540114064704215401849 : Int) * 865114947878458404495912303214516135221412482247530419455801334159779021484179482949066791413207131920674874587176259765625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P04LogP4 * (q11EdgeS005G005082P04LogY ^ 2)) = q11EdgeS005G005082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P04LogY ^ 2) 4 q11EdgeS005G005082P04LogP4 q11EdgeS005G005082P04LogP5 q11EdgeS005G005082P04LogP4_exact hBridge19
theorem q11EdgeS005G005082P04LogP6_exact : (q11EdgeS005G005082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G005082P04LogP6 := by
  have hBridge1 : q11EdgeS005G005082P04LogP6 = N3.frac (24901957450565527047750182516074890704609194379072179179053624347339076020750575577161068773655971310481062571435465390539428829998470481) (3345712194282924234775579260031852573159267575783652471269575205507759384605926555615754224461394968937984056834671030608430689097059809687744140625) := by simp only [q11EdgeS005G005082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P04LogP5 = N3.frac (460816377501134574495178093202077368929223123050868492878505135972609985447025731882828959402540114064704215401849) (865114947878458404495912303214516135221412482247530419455801334159779021484179482949066791413207131920674874587176259765625) := by simp only [q11EdgeS005G005082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P04LogY = N3.frac (-232462439237) (1966560816315) := by simp only [q11EdgeS005G005082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1966560816315 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1966560816315 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3867361444265519170179225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-232462439237 : Int) * (-232462439237 : Int) * (3867361444265519170179225 : Int) = (54038785656015917142169 : Int) * 1966560816315 * 1966560816315 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogY) = N3.frac (54038785656015917142169) (3867361444265519170179225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P04LogY ^ 2) = (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogY) := pow_two q11EdgeS005G005082P04LogY
  have hBridge10 : (q11EdgeS005G005082P04LogY ^ 2) = N3.frac (54038785656015917142169) (3867361444265519170179225) := hBridge9.trans hBridge8
  have hInt11 : (865114947878458404495912303214516135221412482247530419455801334159779021484179482949066791413207131920674874587176259765625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3867361444265519170179225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3345712194282924234775579260031852573159267575783652471269575205507759384605926555615754224461394968937984056834671030608430689097059809687744140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (460816377501134574495178093202077368929223123050868492878505135972609985447025731882828959402540114064704215401849 : Int) * (54038785656015917142169 : Int) * (3345712194282924234775579260031852573159267575783652471269575205507759384605926555615754224461394968937984056834671030608430689097059809687744140625 : Int) = (24901957450565527047750182516074890704609194379072179179053624347339076020750575577161068773655971310481062571435465390539428829998470481 : Int) * 865114947878458404495912303214516135221412482247530419455801334159779021484179482949066791413207131920674874587176259765625 * 3867361444265519170179225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P04LogP5 * (q11EdgeS005G005082P04LogY ^ 2)) = N3.frac (24901957450565527047750182516074890704609194379072179179053624347339076020750575577161068773655971310481062571435465390539428829998470481) (3345712194282924234775579260031852573159267575783652471269575205507759384605926555615754224461394968937984056834671030608430689097059809687744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3345712194282924234775579260031852573159267575783652471269575205507759384605926555615754224461394968937984056834671030608430689097059809687744140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3345712194282924234775579260031852573159267575783652471269575205507759384605926555615754224461394968937984056834671030608430689097059809687744140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (24901957450565527047750182516074890704609194379072179179053624347339076020750575577161068773655971310481062571435465390539428829998470481 : Int) * 3345712194282924234775579260031852573159267575783652471269575205507759384605926555615754224461394968937984056834671030608430689097059809687744140625 = (24901957450565527047750182516074890704609194379072179179053624347339076020750575577161068773655971310481062571435465390539428829998470481 : Int) * 3345712194282924234775579260031852573159267575783652471269575205507759384605926555615754224461394968937984056834671030608430689097059809687744140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P04LogP5 * (q11EdgeS005G005082P04LogY ^ 2)) = q11EdgeS005G005082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P04LogY ^ 2) 5 q11EdgeS005G005082P04LogP5 q11EdgeS005G005082P04LogP6 q11EdgeS005G005082P04LogP5_exact hBridge19
def q11EdgeS005G005082P04LogPositive : QI := ⟨((250480571011 : Rat) / 549755813888), ((125240285507 : Rat) / 274877906944)⟩
theorem q11EdgeS005G005082P04LogPositive_exact : logPos q11EdgeS005G005082P04LogArgument q11EdgeS005G005082P04LogK = q11EdgeS005G005082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G005082P04LogArgument q11EdgeS005G005082P04LogK q11EdgeS005G005082P04LogDown q11EdgeS005G005082P04LogUp q11EdgeS005G005082P04LogY q11EdgeS005G005082P04LogH0 q11EdgeS005G005082P04LogP6 q11EdgeS005G005082P04LogPositive
    q11EdgeS005G005082P04LogDown_exact q11EdgeS005G005082P04LogUp_exact q11EdgeS005G005082P04LogY_exact q11EdgeS005G005082P04LogH0_exact q11EdgeS005G005082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P04LogDown = N3.frac (867049188539) (1099511627776) := by simp only [q11EdgeS005G005082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082P04LogUp = N3.frac (216762297135) (274877906944) := by simp only [q11EdgeS005G005082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G005082P04LogY = N3.frac (-232462439237) (1966560816315) := by simp only [q11EdgeS005G005082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G005082P04LogH0 = N3.frac (1062329276028405597857315954683589467311177079392903561601518160061146350768281007123903752084217682801063054570775237031236) (1057362714073671383272781703928853054159504144969203846001534963973063248480663812493303856171697605680824846717659873046875) := by simp only [q11EdgeS005G005082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G005082P04LogP6 = N3.frac (24901957450565527047750182516074890704609194379072179179053624347339076020750575577161068773655971310481062571435465390539428829998470481) (3345712194282924234775579260031852573159267575783652471269575205507759384605926555615754224461394968937984056834671030608430689097059809687744140625) := by simp only [q11EdgeS005G005082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (867049188539 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G005082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1966560816315 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-232462439237 : Int) * 1 < (0 : Int) * 1966560816315 := by decide +kernel
  have hBridge16 : q11EdgeS005G005082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G005082P04LogY) = N3.frac (232462439237) (1966560816315) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-232462439237) (1966560816315))
  have hInt18 : (1966560816315 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1057362714073671383272781703928853054159504144969203846001534963973063248480663812493303856171697605680824846717659873046875 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2079368082129763134537976823999121904869595377546263615928416147493881377603259910589911726864350994227013891903615948265581766259765625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-232462439237 : Int) * (1062329276028405597857315954683589467311177079392903561601518160061146350768281007123903752084217682801063054570775237031236 : Int) * (2079368082129763134537976823999121904869595377546263615928416147493881377603259910589911726864350994227013891903615948265581766259765625 : Int) = (-246951654778439436977896967511544562105877699589319969037793801690166273770035811885481640099113765194823060282164453654357970921006932 : Int) * 1966560816315 * 1057362714073671383272781703928853054159504144969203846001534963973063248480663812493303856171697605680824846717659873046875 := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogH0) = N3.frac (-246951654778439436977896967511544562105877699589319969037793801690166273770035811885481640099113765194823060282164453654357970921006932) (2079368082129763134537976823999121904869595377546263615928416147493881377603259910589911726864350994227013891903615948265581766259765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2079368082129763134537976823999121904869595377546263615928416147493881377603259910589911726864350994227013891903615948265581766259765625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2079368082129763134537976823999121904869595377546263615928416147493881377603259910589911726864350994227013891903615948265581766259765625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-246951654778439436977896967511544562105877699589319969037793801690166273770035811885481640099113765194823060282164453654357970921006932 : Int) * (2079368082129763134537976823999121904869595377546263615928416147493881377603259910589911726864350994227013891903615948265581766259765625 : Int) = (-493903309556878873955793935023089124211755399178639938075587603380332547540071623770963280198227530389646120564328907308715941842013864 : Int) * 1 * 2079368082129763134537976823999121904869595377546263615928416147493881377603259910589911726864350994227013891903615948265581766259765625 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogH0)) = N3.frac (-493903309556878873955793935023089124211755399178639938075587603380332547540071623770963280198227530389646120564328907308715941842013864) (2079368082129763134537976823999121904869595377546263615928416147493881377603259910589911726864350994227013891903615948265581766259765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1966560816315 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3345712194282924234775579260031852573159267575783652471269575205507759384605926555615754224461394968937984056834671030608430689097059809687744140625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6579546503944077359205559860435223649173822502340610729732162900566623179457232971798653875131210631318315995419246016947797807071811909605908662438358154296875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (232462439237 : Int) * (24901957450565527047750182516074890704609194379072179179053624347339076020750575577161068773655971310481062571435465390539428829998470481 : Int) * (6579546503944077359205559860435223649173822502340610729732162900566623179457232971798653875131210631318315995419246016947797807071811909605908662438358154296875 : Int) = (5788769770734448262624506800698719056161630964176588396847929693007933742109454426238581154757979337104919269251511845215088449046205446992400662997 : Int) * 1966560816315 * 3345712194282924234775579260031852573159267575783652471269575205507759384605926555615754224461394968937984056834671030608430689097059809687744140625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G005082P04LogY) * q11EdgeS005G005082P04LogP6) = N3.frac (5788769770734448262624506800698719056161630964176588396847929693007933742109454426238581154757979337104919269251511845215088449046205446992400662997) (6579546503944077359205559860435223649173822502340610729732162900566623179457232971798653875131210631318315995419246016947797807071811909605908662438358154296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1966560816315 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1966560816315 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3867361444265519170179225 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-232462439237 : Int) * (-232462439237 : Int) * (3867361444265519170179225 : Int) = (54038785656015917142169 : Int) * 1966560816315 * 1966560816315 := by decide +kernel
  have hBridge37 : (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogY) = N3.frac (54038785656015917142169) (3867361444265519170179225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G005082P04LogY ^ 2) = (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogY) := pow_two q11EdgeS005G005082P04LogY
  have hBridge39 : (q11EdgeS005G005082P04LogY ^ 2) = N3.frac (54038785656015917142169) (3867361444265519170179225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3867361444265519170179225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3867361444265519170179225 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3867361444265519170179225 - (54038785656015917142169 : Int) * 1) * (3867361444265519170179225 : Int) = (3813322658609503253037056 : Int) * 1 * 3867361444265519170179225 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G005082P04LogY ^ 2)) = N3.frac (3813322658609503253037056) (3867361444265519170179225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6579546503944077359205559860435223649173822502340610729732162900566623179457232971798653875131210631318315995419246016947797807071811909605908662438358154296875 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3867361444265519170179225 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6487610255324846400621505292759866713482340922778932806471188912322889943317519067227423141234835741867063284916718566469397576804600657063996450406400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3813322658609503253037056 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (5788769770734448262624506800698719056161630964176588396847929693007933742109454426238581154757979337104919269251511845215088449046205446992400662997 : Int) * 3867361444265519170179225 * (6487610255324846400621505292759866713482340922778932806471188912322889943317519067227423141234835741867063284916718566469397576804600657063996450406400000000000 : Int) = (5788769770734448262624506800698719056161630964176588396847929693007933742109454426238581154757979337104919269251511845215088449046205446992400662997 : Int) * 6579546503944077359205559860435223649173822502340610729732162900566623179457232971798653875131210631318315995419246016947797807071811909605908662438358154296875 * (3813322658609503253037056 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G005082P04LogY) * q11EdgeS005G005082P04LogP6) / ((1 : Rat) - (q11EdgeS005G005082P04LogY ^ 2))) = N3.frac (5788769770734448262624506800698719056161630964176588396847929693007933742109454426238581154757979337104919269251511845215088449046205446992400662997) (6487610255324846400621505292759866713482340922778932806471188912322889943317519067227423141234835741867063284916718566469397576804600657063996450406400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (6487610255324846400621505292759866713482340922778932806471188912322889943317519067227423141234835741867063284916718566469397576804600657063996450406400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (3243805127662423200310752646379933356741170461389466403235594456161444971658759533613711570617417870933531642458359283234698788402300328531998225203200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (5788769770734448262624506800698719056161630964176588396847929693007933742109454426238581154757979337104919269251511845215088449046205446992400662997 : Int) * (3243805127662423200310752646379933356741170461389466403235594456161444971658759533613711570617417870933531642458359283234698788402300328531998225203200000000000 : Int) = (5788769770734448262624506800698719056161630964176588396847929693007933742109454426238581154757979337104919269251511845215088449046205446992400662997 : Int) * 1 * 6487610255324846400621505292759866713482340922778932806471188912322889943317519067227423141234835741867063284916718566469397576804600657063996450406400000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G005082P04LogY) * q11EdgeS005G005082P04LogP6) / ((1 : Rat) - (q11EdgeS005G005082P04LogY ^ 2)))) = N3.frac (5788769770734448262624506800698719056161630964176588396847929693007933742109454426238581154757979337104919269251511845215088449046205446992400662997) (3243805127662423200310752646379933356741170461389466403235594456161444971658759533613711570617417870933531642458359283234698788402300328531998225203200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G005082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G005082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G005082P04LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G005082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((216762297135 : Int) * 1099511627776 - (867049188539 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G005082P04LogUp - q11EdgeS005G005082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (867049188539 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (867049188539 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (867049188539 : Int) = (1 : Int) * 1099511627776 * (867049188539 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G005082P04LogUp - q11EdgeS005G005082P04LogDown) / q11EdgeS005G005082P04LogDown) = N3.frac (1) (867049188539) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2079368082129763134537976823999121904869595377546263615928416147493881377603259910589911726864350994227013891903615948265581766259765625 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3243805127662423200310752646379933356741170461389466403235594456161444971658759533613711570617417870933531642458359283234698788402300328531998225203200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (7136371280857331040683655822035853384830575015056826087118307803555178937649270973950165455358319316053769613408390423116337334485060722770396095447040000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-493903309556878873955793935023089124211755399178639938075587603380332547540071623770963280198227530389646120564328907308715941842013864 : Int) * 3243805127662423200310752646379933356741170461389466403235594456161444971658759533613711570617417870933531642458359283234698788402300328531998225203200000000000 - (5788769770734448262624506800698719056161630964176588396847929693007933742109454426238581154757979337104919269251511845215088449046205446992400662997 : Int) * 2079368082129763134537976823999121904869595377546263615928416147493881377603259910589911726864350994227013891903615948265581766259765625) * (7136371280857331040683655822035853384830575015056826087118307803555178937649270973950165455358319316053769613408390423116337334485060722770396095447040000000000 : Int) = (-1695071413358658134805672547617822651053388526436105037563644947244068588045996923874921075597773500590610844602314542948607450049445398550507348891380813428539 : Int) * 2079368082129763134537976823999121904869595377546263615928416147493881377603259910589911726864350994227013891903615948265581766259765625 * 3243805127662423200310752646379933356741170461389466403235594456161444971658759533613711570617417870933531642458359283234698788402300328531998225203200000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082P04LogY) * q11EdgeS005G005082P04LogP6) / ((1 : Rat) - (q11EdgeS005G005082P04LogY ^ 2))))) = N3.frac (-1695071413358658134805672547617822651053388526436105037563644947244068588045996923874921075597773500590610844602314542948607450049445398550507348891380813428539) (7136371280857331040683655822035853384830575015056826087118307803555178937649270973950165455358319316053769613408390423116337334485060722770396095447040000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G005082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7136371280857331040683655822035853384830575015056826087118307803555178937649270973950165455358319316053769613408390423116337334485060722770396095447040000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (348455628948111867220881631935344403556180420657071586285073623220467721564905809274910422624917935354187969404706563628727408910403355604023246848000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1695071413358658134805672547617822651053388526436105037563644947244068588045996923874921075597773500590610844602314542948607450049445398550507348891380813428539 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 7136371280857331040683655822035853384830575015056826087118307803555178937649270973950165455358319316053769613408390423116337334485060722770396095447040000000000) * (348455628948111867220881631935344403556180420657071586285073623220467721564905809274910422624917935354187969404706563628727408910403355604023246848000000000000000000000 : Int) = (158763877900222972819576152154556604297850524094999736591839274919512496480866279475064060373548035425319682682334829529427843395185949790651408346018012745673949108241 : Int) * 7136371280857331040683655822035853384830575015056826087118307803555178937649270973950165455358319316053769613408390423116337334485060722770396095447040000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082P04LogY) * q11EdgeS005G005082P04LogP6) / ((1 : Rat) - (q11EdgeS005G005082P04LogY ^ 2))))) + ((q11EdgeS005G005082P04LogK : Rat) * L2.lo)) = N3.frac (158763877900222972819576152154556604297850524094999736591839274919512496480866279475064060373548035425319682682334829529427843395185949790651408346018012745673949108241) (348455628948111867220881631935344403556180420657071586285073623220467721564905809274910422624917935354187969404706563628727408910403355604023246848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2079368082129763134537976823999121904869595377546263615928416147493881377603259910589911726864350994227013891903615948265581766259765625 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3243805127662423200310752646379933356741170461389466403235594456161444971658759533613711570617417870933531642458359283234698788402300328531998225203200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (35681856404286655203418279110179266924152875075284130435591539017775894688246354869750827276791596580268848067041952115581686672425303613851980477235200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-493903309556878873955793935023089124211755399178639938075587603380332547540071623770963280198227530389646120564328907308715941842013864 : Int) * 3243805127662423200310752646379933356741170461389466403235594456161444971658759533613711570617417870933531642458359283234698788402300328531998225203200000000000 + (5788769770734448262624506800698719056161630964176588396847929693007933742109454426238581154757979337104919269251511845215088449046205446992400662997 : Int) * 2079368082129763134537976823999121904869595377546263615928416147493881377603259910589911726864350994227013891903615948265581766259765625) * (35681856404286655203418279110179266924152875075284130435591539017775894688246354869750827276791596580268848067041952115581686672425303613851980477235200000000000 : Int) = (-8475357066665937739072204876311374105651570812944969306606339791489688486983810077048197380611618717548378677595264490819503989652495046873520224623071252556761 : Int) * 2079368082129763134537976823999121904869595377546263615928416147493881377603259910589911726864350994227013891903615948265581766259765625 * 3243805127662423200310752646379933356741170461389466403235594456161444971658759533613711570617417870933531642458359283234698788402300328531998225203200000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082P04LogY) * q11EdgeS005G005082P04LogP6) / ((1 : Rat) - (q11EdgeS005G005082P04LogY ^ 2))))) = N3.frac (-8475357066665937739072204876311374105651570812944969306606339791489688486983810077048197380611618717548378677595264490819503989652495046873520224623071252556761) (35681856404286655203418279110179266924152875075284130435591539017775894688246354869750827276791596580268848067041952115581686672425303613851980477235200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (35681856404286655203418279110179266924152875075284130435591539017775894688246354869750827276791596580268848067041952115581686672425303613851980477235200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (867049188539 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (35681856404286655203418279110179266924152875075284130435591539017775894688246354869750827276791596580268848067041952115581686672425303613851980477235200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-8475357066665937739072204876311374105651570812944969306606339791489688486983810077048197380611618717548378677595264490819503989652495046873520224623071252556761 : Int) * 867049188539 + (1 : Int) * 35681856404286655203418279110179266924152875075284130435591539017775894688246354869750827276791596580268848067041952115581686672425303613851980477235200000000000) * (35681856404286655203418279110179266924152875075284130435591539017775894688246354869750827276791596580268848067041952115581686672425303613851980477235200000000000 : Int) = (-8475357066624784530147101684134937099949560143567848427183964994885955869626968709551398735562917792410620751535114226402647215438093861861554023586271252556761 : Int) * 35681856404286655203418279110179266924152875075284130435591539017775894688246354869750827276791596580268848067041952115581686672425303613851980477235200000000000 * 867049188539 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082P04LogY) * q11EdgeS005G005082P04LogP6) / ((1 : Rat) - (q11EdgeS005G005082P04LogY ^ 2))))) + ((q11EdgeS005G005082P04LogUp - q11EdgeS005G005082P04LogDown) / q11EdgeS005G005082P04LogDown)) = N3.frac (-8475357066624784530147101684134937099949560143567848427183964994885955869626968709551398735562917792410620751535114226402647215438093861861554023586271252556761) (35681856404286655203418279110179266924152875075284130435591539017775894688246354869750827276791596580268848067041952115581686672425303613851980477235200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G005082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (35681856404286655203418279110179266924152875075284130435591539017775894688246354869750827276791596580268848067041952115581686672425303613851980477235200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (348455628948111867220881631935344403556180420657071586285073623220467721564905809274910422624917935354187969404706563628727408910403355604023246848000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-8475357066624784530147101684134937099949560143567848427183964994885955869626968709551398735562917792410620751535114226402647215438093861861554023586271252556761 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 35681856404286655203418279110179266924152875075284130435591539017775894688246354869750827276791596580268848067041952115581686672425303613851980477235200000000000) * (348455628948111867220881631935344403556180420657071586285073623220467721564905809274910422624917935354187969404706563628727408910403355604023246848000000000000000000000 : Int) = (158763877901868540631265047763525967681842719092293252485964398126638191803508930342651780462553856376610544974847037389981152798273597085637388888430689681218734073839 : Int) * 35681856404286655203418279110179266924152875075284130435591539017775894688246354869750827276791596580268848067041952115581686672425303613851980477235200000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082P04LogY) * q11EdgeS005G005082P04LogP6) / ((1 : Rat) - (q11EdgeS005G005082P04LogY ^ 2))))) + ((q11EdgeS005G005082P04LogUp - q11EdgeS005G005082P04LogDown) / q11EdgeS005G005082P04LogDown)) + ((q11EdgeS005G005082P04LogK : Rat) * L2.hi)) = N3.frac (158763877901868540631265047763525967681842719092293252485964398126638191803508930342651780462553856376610544974847037389981152798273597085637388888430689681218734073839) (348455628948111867220881631935344403556180420657071586285073623220467721564905809274910422624917935354187969404706563628727408910403355604023246848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (348455628948111867220881631935344403556180420657071586285073623220467721564905809274910422624917935354187969404706563628727408910403355604023246848000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (500961142022 : Int) * 348455628948111867220881631935344403556180420657071586285073623220467721564905809274910422624917935354187969404706563628727408910403355604023246848000000000000000000000 ≤ (158763877900222972819576152154556604297850524094999736591839274919512496480866279475064060373548035425319682682334829529427843395185949790651408346018012745673949108241 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (158763877900222972819576152154556604297850524094999736591839274919512496480866279475064060373548035425319682682334829529427843395185949790651408346018012745673949108241 : Int) * 1099511627776 < ((500961142022 : Int)+1) * 348455628948111867220881631935344403556180420657071586285073623220467721564905809274910422624917935354187969404706563628727408910403355604023246848000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082P04LogY) * q11EdgeS005G005082P04LogP6) / ((1 : Rat) - (q11EdgeS005G005082P04LogY ^ 2))))) + ((q11EdgeS005G005082P04LogK : Rat) * L2.lo))) = N3.frac (500961142022) 1099511627776 := root129_rdn_cert (500961142022 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (348455628948111867220881631935344403556180420657071586285073623220467721564905809274910422624917935354187969404706563628727408910403355604023246848000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((500961142028 : Int)-1) * 348455628948111867220881631935344403556180420657071586285073623220467721564905809274910422624917935354187969404706563628727408910403355604023246848000000000000000000000 < (158763877901868540631265047763525967681842719092293252485964398126638191803508930342651780462553856376610544974847037389981152798273597085637388888430689681218734073839 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (158763877901868540631265047763525967681842719092293252485964398126638191803508930342651780462553856376610544974847037389981152798273597085637388888430689681218734073839 : Int) * 1099511627776 ≤ (500961142028 : Int) * 348455628948111867220881631935344403556180420657071586285073623220467721564905809274910422624917935354187969404706563628727408910403355604023246848000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082P04LogY) * q11EdgeS005G005082P04LogP6) / ((1 : Rat) - (q11EdgeS005G005082P04LogY ^ 2))))) + ((q11EdgeS005G005082P04LogUp - q11EdgeS005G005082P04LogDown) / q11EdgeS005G005082P04LogDown)) + ((q11EdgeS005G005082P04LogK : Rat) * L2.hi))) = N3.frac (500961142028) 1099511627776 := root129_rup_cert (500961142028 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G005082P04LogPositive.lo = N3.frac (250480571011) (549755813888) := by simp only [q11EdgeS005G005082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G005082P04LogPositive.hi = N3.frac (125240285507) (274877906944) := by simp only [q11EdgeS005G005082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (500961142022 : Int) * 549755813888 = (250480571011 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082P04LogY) * q11EdgeS005G005082P04LogP6) / ((1 : Rat) - (q11EdgeS005G005082P04LogY ^ 2))))) + ((q11EdgeS005G005082P04LogK : Rat) * L2.lo))) = q11EdgeS005G005082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (500961142028 : Int) * 274877906944 = (125240285507 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G005082P04LogY * q11EdgeS005G005082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082P04LogY) * q11EdgeS005G005082P04LogP6) / ((1 : Rat) - (q11EdgeS005G005082P04LogY ^ 2))))) + ((q11EdgeS005G005082P04LogUp - q11EdgeS005G005082P04LogDown) / q11EdgeS005G005082P04LogDown)) + ((q11EdgeS005G005082P04LogK : Rat) * L2.hi))) = q11EdgeS005G005082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G005082P04LogValue : QI := ⟨((250480571011 : Rat) / 549755813888), ((125240285507 : Rat) / 274877906944)⟩
theorem q11EdgeS005G005082P04LogValue_exact : logI q11EdgeS005G005082P04LogArgument = q11EdgeS005G005082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G005082P04LogArgument q11EdgeS005G005082P04LogK q11EdgeS005G005082P04LogPositive q11EdgeS005G005082P04LogValue q11EdgeS005G005082P04LogK_exact q11EdgeS005G005082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P04LogArgument = N3.frac (200304317506111725154848703591568209576201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (127003709306597597437112105862930025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 127003709306597597437112105862930025000000 < (200304317506111725154848703591568209576201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G005082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082P04LogPositive.lo = N3.frac (250480571011) (549755813888) := by simp only [q11EdgeS005G005082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G005082P04LogPositive.hi = N3.frac (125240285507) (274877906944) := by simp only [q11EdgeS005G005082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G005082P04LogValue.lo = N3.frac (250480571011) (549755813888) := by simp only [q11EdgeS005G005082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G005082P04LogValue.hi = N3.frac (125240285507) (274877906944) := by simp only [q11EdgeS005G005082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (250480571011 : Int) * 549755813888 = (250480571011 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G005082P04LogPositive.lo = q11EdgeS005G005082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (125240285507 : Int) * 274877906944 = (125240285507 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G005082P04LogPositive.hi = q11EdgeS005G005082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G005082P04AtanMagnitude : Rat := ((190510506758539326851 : Rat) / 404981560470000000000)
def q11EdgeS005G005082P04AtanReduced : Rat := ((190510506758539326851 : Rat) / 404981560470000000000)
def q11EdgeS005G005082P04AtanRatio : Rat := ((-23960546952921346298 : Rat) / 1000473627698539326851)
def q11EdgeS005G005082P04AtanDown : Rat := ((-3291553527 : Rat) / 137438953472)
def q11EdgeS005G005082P04AtanUp : Rat := ((-26332428215 : Rat) / 1099511627776)
def q11EdgeS005G005082P04AtanIndex : Nat := 2
theorem q11EdgeS005G005082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G005082P04AtanArgument = q11EdgeS005G005082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G005082P04AtanArgument = N3.frac (190510506758539326851) (404981560470000000000) := by simp only [q11EdgeS005G005082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 404981560470000000000 ≤ (190510506758539326851 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G005082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G005082P04AtanMagnitude = N3.frac (190510506758539326851) (404981560470000000000) := by simp only [q11EdgeS005G005082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (190510506758539326851 : Int) * 404981560470000000000 = (190510506758539326851 : Int) * 404981560470000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G005082P04AtanArgument = q11EdgeS005G005082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G005082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G005082P04AtanMagnitude = q11EdgeS005G005082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G005082P04AtanMagnitude = N3.frac (190510506758539326851) (404981560470000000000) := by simp only [q11EdgeS005G005082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (190510506758539326851 : Int) * 1 ≤ (1 : Int) * 404981560470000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G005082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G005082P04AtanReduced = N3.frac (190510506758539326851) (404981560470000000000) := by simp only [q11EdgeS005G005082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (190510506758539326851 : Int) * 404981560470000000000 = (190510506758539326851 : Int) * 404981560470000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G005082P04AtanMagnitude = q11EdgeS005G005082P04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G005082P04AtanIndex_exact : atIdx q11EdgeS005G005082P04AtanReduced = q11EdgeS005G005082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G005082P04AtanReduced = N3.frac (190510506758539326851) (404981560470000000000) := by simp only [q11EdgeS005G005082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 404981560470000000000 ≤ (190510506758539326851 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G005082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (3 : Int) * 404981560470000000000 ≤ (190510506758539326851 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G005082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (190510506758539326851 : Int) * 8 < (5 : Int) * 404981560470000000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G005082P04AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G005082P04AtanIndex]
theorem q11EdgeS005G005082P04AtanRatio_exact : (q11EdgeS005G005082P04AtanReduced - (q11EdgeS005G005082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G005082P04AtanReduced * ((q11EdgeS005G005082P04AtanIndex : Rat) / 4)) = q11EdgeS005G005082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G005082P04AtanReduced = N3.frac (190510506758539326851) (404981560470000000000) := by simp only [q11EdgeS005G005082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G005082P04AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G005082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G005082P04AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G005082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((190510506758539326851 : Int) * 2 - (1 : Int) * 404981560470000000000) * (404981560470000000000 : Int) = (-11980273476460673149 : Int) * 404981560470000000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G005082P04AtanReduced - ((q11EdgeS005G005082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-11980273476460673149) (404981560470000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (809963120940000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (190510506758539326851 : Int) * (1 : Int) * (809963120940000000000 : Int) = (190510506758539326851 : Int) * 404981560470000000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082P04AtanReduced * ((q11EdgeS005G005082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (190510506758539326851) (809963120940000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (809963120940000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (809963120940000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 809963120940000000000 + (190510506758539326851 : Int) * 1) * (809963120940000000000 : Int) = (1000473627698539326851 : Int) * 1 * 809963120940000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G005082P04AtanReduced * ((q11EdgeS005G005082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1000473627698539326851) (809963120940000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (809963120940000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1000473627698539326851 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1000473627698539326851 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-11980273476460673149 : Int) * 809963120940000000000 * (1000473627698539326851 : Int) = (-23960546952921346298 : Int) * 404981560470000000000 * (1000473627698539326851 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G005082P04AtanReduced - ((q11EdgeS005G005082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G005082P04AtanReduced * ((q11EdgeS005G005082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-23960546952921346298) (1000473627698539326851) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G005082P04AtanRatio = N3.frac (-23960546952921346298) (1000473627698539326851) := by simp only [q11EdgeS005G005082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1000473627698539326851 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1000473627698539326851 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-23960546952921346298 : Int) * 1000473627698539326851 = (-23960546952921346298 : Int) * 1000473627698539326851 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G005082P04AtanReduced - ((q11EdgeS005G005082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G005082P04AtanReduced * ((q11EdgeS005G005082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G005082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G005082P04AtanDown_exact : rdn q11EdgeS005G005082P04AtanRatio = q11EdgeS005G005082P04AtanDown := by
  have hBridge1 : q11EdgeS005G005082P04AtanRatio = N3.frac (-23960546952921346298) (1000473627698539326851) := by simp only [q11EdgeS005G005082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1000473627698539326851 : Nat) := by decide +kernel
  have hInt3 : (-26332428216 : Int) * 1000473627698539326851 ≤ (-23960546952921346298 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-23960546952921346298 : Int) * 1099511627776 < ((-26332428216 : Int)+1) * 1000473627698539326851 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G005082P04AtanRatio) = N3.frac (-26332428216) 1099511627776 := root129_rdn_cert (-26332428216 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G005082P04AtanDown = N3.frac (-3291553527) (137438953472) := by simp only [q11EdgeS005G005082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-26332428216 : Int) * 137438953472 = (-3291553527 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G005082P04AtanRatio) = q11EdgeS005G005082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G005082P04AtanUp_exact : rup q11EdgeS005G005082P04AtanRatio = q11EdgeS005G005082P04AtanUp := by
  have hBridge1 : q11EdgeS005G005082P04AtanRatio = N3.frac (-23960546952921346298) (1000473627698539326851) := by simp only [q11EdgeS005G005082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1000473627698539326851 : Nat) := by decide +kernel
  have hInt3 : ((-26332428215 : Int)-1) * 1000473627698539326851 < (-23960546952921346298 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-23960546952921346298 : Int) * 1099511627776 ≤ (-26332428215 : Int) * 1000473627698539326851 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G005082P04AtanRatio) = N3.frac (-26332428215) 1099511627776 := root129_rup_cert (-26332428215 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G005082P04AtanUp = N3.frac (-26332428215) (1099511627776) := by simp only [q11EdgeS005G005082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-26332428215 : Int) * 1099511627776 = (-26332428215 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G005082P04AtanRatio) = q11EdgeS005G005082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G005082P04AtanH0 : Rat := ((925712469664873963391852136946714572105782926609559093301732457381846754467505032647410398437045363535841155034413 : Rat) / (385 * 2 ^ 370))
def q11EdgeS005G005082P04AtanH1 : Rat := ((48999316728239680800991210043023224497967149546596291101293511982919048270159361578404696489 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS005G005082P04AtanH2 : Rat := ((518766448257826131968397102486042466739496903037375601693674496773133 : Rat) / (385 * 2 ^ 222))
def q11EdgeS005G005082P04AtanH3 : Rat := ((3923181042769718060480299183822928674126491495 : Rat) / (77 * 2 ^ 148))
def q11EdgeS005G005082P04AtanH4 : Rat := ((207686616324674434145063 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G005082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G005082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G005082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G005082P04AtanP1 : Rat := ((10834324621106139729 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G005082P04AtanP2 : Rat := ((117382589995506698199353201060072193441 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G005082P04AtanP3 : Rat := ((1271761084877525455963109944684867602171099586193263317489 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G005082P04AtanP4 : Rat := ((13778672434053229193997019891515735071853634139031904746717777706812923420481 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G005082P04AtanP5 : Rat := ((149282609998419364439208078129501409615990121980601842957073182639498614220788199108248606389649 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G005082P04AtanP6 : Rat := ((1617376257008860506996528860390478531044004040388987017161491451638313909386190203234018126016059628994854013265121 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G005082P04AtanH6_exact : hsum (-q11EdgeS005G005082P04AtanDown ^ 2) 6 0 = q11EdgeS005G005082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G005082P04AtanDown = N3.frac (-3291553527) (137438953472) := by simp only [q11EdgeS005G005082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3291553527 : Int) * (-3291553527 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10834324621106139729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G005082P04AtanDown * q11EdgeS005G005082P04AtanDown) = N3.frac (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P04AtanDown ^ 2) = (q11EdgeS005G005082P04AtanDown * q11EdgeS005G005082P04AtanDown) := pow_two q11EdgeS005G005082P04AtanDown
  have hBridge8 : (q11EdgeS005G005082P04AtanDown ^ 2) = N3.frac (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P04AtanDown ^ 2)) = N3.frac (-10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G005082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G005082P04AtanH5_exact : hsum (-q11EdgeS005G005082P04AtanDown ^ 2) 5 1 = q11EdgeS005G005082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G005082P04AtanDown = N3.frac (-3291553527) (137438953472) := by simp only [q11EdgeS005G005082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3291553527 : Int) * (-3291553527 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10834324621106139729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G005082P04AtanDown * q11EdgeS005G005082P04AtanDown) = N3.frac (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P04AtanDown ^ 2) = (q11EdgeS005G005082P04AtanDown * q11EdgeS005G005082P04AtanDown) := pow_two q11EdgeS005G005082P04AtanDown
  have hBridge8 : (q11EdgeS005G005082P04AtanDown ^ 2) = N3.frac (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P04AtanDown ^ 2)) = N3.frac (-10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-10834324621106139729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P04AtanDown ^ 2)) * q11EdgeS005G005082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G005082P04AtanDown ^ 2)) * q11EdgeS005G005082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G005082P04AtanDown ^ 2)) * q11EdgeS005G005082P04AtanH6)) = q11EdgeS005G005082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P04AtanDown ^ 2) 5 0 q11EdgeS005G005082P04AtanH6 q11EdgeS005G005082P04AtanH5 q11EdgeS005G005082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_25cf843ddb755013 : q11EdgeS005G005082P04AtanH4 = N3.frac (207686616324674434145063) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G005082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P04AtanH4_exact : hsum (-q11EdgeS005G005082P04AtanDown ^ 2) 4 2 = q11EdgeS005G005082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G005082P04AtanDown = N3.frac (-3291553527) (137438953472) := by simp only [q11EdgeS005G005082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3291553527 : Int) * (-3291553527 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10834324621106139729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G005082P04AtanDown * q11EdgeS005G005082P04AtanDown) = N3.frac (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P04AtanDown ^ 2) = (q11EdgeS005G005082P04AtanDown * q11EdgeS005G005082P04AtanDown) := pow_two q11EdgeS005G005082P04AtanDown
  have hBridge8 : (q11EdgeS005G005082P04AtanDown ^ 2) = N3.frac (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P04AtanDown ^ 2)) = N3.frac (-10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P04AtanH4 = N3.frac (207686616324674434145063) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_25cf843ddb755013
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10834324621106139729 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-10834324621106139729 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P04AtanDown ^ 2)) * q11EdgeS005G005082P04AtanH5) = N3.frac (-10834324621106139729) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-10834324621106139729 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207686616324674434145063 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G005082P04AtanDown ^ 2)) * q11EdgeS005G005082P04AtanH5)) = N3.frac (207686616324674434145063) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207686616324674434145063 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207686616324674434145063 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G005082P04AtanDown ^ 2)) * q11EdgeS005G005082P04AtanH5)) = q11EdgeS005G005082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P04AtanDown ^ 2) 4 1 q11EdgeS005G005082P04AtanH5 q11EdgeS005G005082P04AtanH4 q11EdgeS005G005082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3c0b0e68be96c2be : q11EdgeS005G005082P04AtanH3 = N3.frac (3923181042769718060480299183822928674126491495) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G005082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P04AtanH3_exact : hsum (-q11EdgeS005G005082P04AtanDown ^ 2) 3 3 = q11EdgeS005G005082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G005082P04AtanDown = N3.frac (-3291553527) (137438953472) := by simp only [q11EdgeS005G005082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3291553527 : Int) * (-3291553527 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10834324621106139729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G005082P04AtanDown * q11EdgeS005G005082P04AtanDown) = N3.frac (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P04AtanDown ^ 2) = (q11EdgeS005G005082P04AtanDown * q11EdgeS005G005082P04AtanDown) := pow_two q11EdgeS005G005082P04AtanDown
  have hBridge8 : (q11EdgeS005G005082P04AtanDown ^ 2) = N3.frac (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P04AtanDown ^ 2)) = N3.frac (-10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P04AtanH3 = N3.frac (3923181042769718060480299183822928674126491495) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_3c0b0e68be96c2be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P04AtanH4 = N3.frac (207686616324674434145063) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_25cf843ddb755013
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10834324621106139729 : Int) * (207686616324674434145063 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-250016024524516061426747451883278703723103 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P04AtanDown ^ 2)) * q11EdgeS005G005082P04AtanH4) = N3.frac (-250016024524516061426747451883278703723103) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-250016024524516061426747451883278703723103 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3923181042769718060480299183822928674126491495 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G005082P04AtanDown ^ 2)) * q11EdgeS005G005082P04AtanH4)) = N3.frac (3923181042769718060480299183822928674126491495) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3923181042769718060480299183822928674126491495 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3923181042769718060480299183822928674126491495 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G005082P04AtanDown ^ 2)) * q11EdgeS005G005082P04AtanH4)) = q11EdgeS005G005082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P04AtanDown ^ 2) 3 2 q11EdgeS005G005082P04AtanH4 q11EdgeS005G005082P04AtanH3 q11EdgeS005G005082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6abcb2d1fbffe64b : q11EdgeS005G005082P04AtanH2 = N3.frac (518766448257826131968397102486042466739496903037375601693674496773133) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G005082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P04AtanH2_exact : hsum (-q11EdgeS005G005082P04AtanDown ^ 2) 2 4 = q11EdgeS005G005082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G005082P04AtanDown = N3.frac (-3291553527) (137438953472) := by simp only [q11EdgeS005G005082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3291553527 : Int) * (-3291553527 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10834324621106139729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G005082P04AtanDown * q11EdgeS005G005082P04AtanDown) = N3.frac (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P04AtanDown ^ 2) = (q11EdgeS005G005082P04AtanDown * q11EdgeS005G005082P04AtanDown) := pow_two q11EdgeS005G005082P04AtanDown
  have hBridge8 : (q11EdgeS005G005082P04AtanDown ^ 2) = N3.frac (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P04AtanDown ^ 2)) = N3.frac (-10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P04AtanH2 = N3.frac (518766448257826131968397102486042466739496903037375601693674496773133) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_6abcb2d1fbffe64b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P04AtanH3 = N3.frac (3923181042769718060480299183822928674126491495) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_3c0b0e68be96c2be
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-10834324621106139729 : Int) * (3923181042769718060480299183822928674126491495 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-42505016964736815788587587817084745603625419306083713514000104855 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P04AtanDown ^ 2)) * q11EdgeS005G005082P04AtanH3) = N3.frac (-42505016964736815788587587817084745603625419306083713514000104855) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-42505016964736815788587587817084745603625419306083713514000104855 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (518766448257826131968397102486042466739496903037375601693674496773133 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G005082P04AtanDown ^ 2)) * q11EdgeS005G005082P04AtanH3)) = N3.frac (518766448257826131968397102486042466739496903037375601693674496773133) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (518766448257826131968397102486042466739496903037375601693674496773133 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (518766448257826131968397102486042466739496903037375601693674496773133 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G005082P04AtanDown ^ 2)) * q11EdgeS005G005082P04AtanH3)) = q11EdgeS005G005082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P04AtanDown ^ 2) 2 3 q11EdgeS005G005082P04AtanH3 q11EdgeS005G005082P04AtanH2 q11EdgeS005G005082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_390d71266ef428c7 : q11EdgeS005G005082P04AtanH1 = N3.frac (48999316728239680800991210043023224497967149546596291101293511982919048270159361578404696489) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G005082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P04AtanH1_exact : hsum (-q11EdgeS005G005082P04AtanDown ^ 2) 1 5 = q11EdgeS005G005082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G005082P04AtanDown = N3.frac (-3291553527) (137438953472) := by simp only [q11EdgeS005G005082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3291553527 : Int) * (-3291553527 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10834324621106139729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G005082P04AtanDown * q11EdgeS005G005082P04AtanDown) = N3.frac (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P04AtanDown ^ 2) = (q11EdgeS005G005082P04AtanDown * q11EdgeS005G005082P04AtanDown) := pow_two q11EdgeS005G005082P04AtanDown
  have hBridge8 : (q11EdgeS005G005082P04AtanDown ^ 2) = N3.frac (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P04AtanDown ^ 2)) = N3.frac (-10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P04AtanH1 = N3.frac (48999316728239680800991210043023224497967149546596291101293511982919048270159361578404696489) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_390d71266ef428c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P04AtanH2 = N3.frac (518766448257826131968397102486042466739496903037375601693674496773133) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_6abcb2d1fbffe64b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-10834324621106139729 : Int) * (518766448257826131968397102486042466739496903037375601693674496773133 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-5620484102963549947754778109145834111269558663433309879539193223583918465309304711100957 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P04AtanDown ^ 2)) * q11EdgeS005G005082P04AtanH2) = N3.frac (-5620484102963549947754778109145834111269558663433309879539193223583918465309304711100957) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-5620484102963549947754778109145834111269558663433309879539193223583918465309304711100957 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48999316728239680800991210043023224497967149546596291101293511982919048270159361578404696489 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G005082P04AtanDown ^ 2)) * q11EdgeS005G005082P04AtanH2)) = N3.frac (48999316728239680800991210043023224497967149546596291101293511982919048270159361578404696489) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48999316728239680800991210043023224497967149546596291101293511982919048270159361578404696489 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48999316728239680800991210043023224497967149546596291101293511982919048270159361578404696489 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G005082P04AtanDown ^ 2)) * q11EdgeS005G005082P04AtanH2)) = q11EdgeS005G005082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P04AtanDown ^ 2) 1 4 q11EdgeS005G005082P04AtanH2 q11EdgeS005G005082P04AtanH1 q11EdgeS005G005082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_452cc952d8cf1eff : q11EdgeS005G005082P04AtanH0 = N3.frac (925712469664873963391852136946714572105782926609559093301732457381846754467505032647410398437045363535841155034413) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G005082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P04AtanH0_exact : hsum (-q11EdgeS005G005082P04AtanDown ^ 2) 0 6 = q11EdgeS005G005082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G005082P04AtanDown = N3.frac (-3291553527) (137438953472) := by simp only [q11EdgeS005G005082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3291553527 : Int) * (-3291553527 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10834324621106139729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G005082P04AtanDown * q11EdgeS005G005082P04AtanDown) = N3.frac (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P04AtanDown ^ 2) = (q11EdgeS005G005082P04AtanDown * q11EdgeS005G005082P04AtanDown) := pow_two q11EdgeS005G005082P04AtanDown
  have hBridge8 : (q11EdgeS005G005082P04AtanDown ^ 2) = N3.frac (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P04AtanDown ^ 2)) = N3.frac (-10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P04AtanH0 = N3.frac (925712469664873963391852136946714572105782926609559093301732457381846754467505032647410398437045363535841155034413) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_452cc952d8cf1eff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P04AtanH1 = N3.frac (48999316728239680800991210043023224497967149546596291101293511982919048270159361578404696489) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_390d71266ef428c7
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-10834324621106139729 : Int) * (48999316728239680800991210043023224497967149546596291101293511982919048270159361578404696489 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-176958167882048371296693531513657566806161472056932525909935235011331593678200103718294686165849947468889903827 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P04AtanDown ^ 2)) * q11EdgeS005G005082P04AtanH1) = N3.frac (-176958167882048371296693531513657566806161472056932525909935235011331593678200103718294686165849947468889903827) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-176958167882048371296693531513657566806161472056932525909935235011331593678200103718294686165849947468889903827 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (925712469664873963391852136946714572105782926609559093301732457381846754467505032647410398437045363535841155034413 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G005082P04AtanDown ^ 2)) * q11EdgeS005G005082P04AtanH1)) = N3.frac (925712469664873963391852136946714572105782926609559093301732457381846754467505032647410398437045363535841155034413) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (925712469664873963391852136946714572105782926609559093301732457381846754467505032647410398437045363535841155034413 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (925712469664873963391852136946714572105782926609559093301732457381846754467505032647410398437045363535841155034413 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G005082P04AtanDown ^ 2)) * q11EdgeS005G005082P04AtanH1)) = q11EdgeS005G005082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P04AtanDown ^ 2) 0 5 q11EdgeS005G005082P04AtanH1 q11EdgeS005G005082P04AtanH0 q11EdgeS005G005082P04AtanH1_exact hBridge33
theorem q11EdgeS005G005082P04AtanP0_exact : (q11EdgeS005G005082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G005082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G005082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G005082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c7c10f4cb765c072 : q11EdgeS005G005082P04AtanP1 = N3.frac (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G005082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P04AtanP1_exact : (q11EdgeS005G005082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G005082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G005082P04AtanP1 = N3.frac (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c7c10f4cb765c072
  have hBridge2 : q11EdgeS005G005082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P04AtanDown = N3.frac (-3291553527) (137438953472) := by simp only [q11EdgeS005G005082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3291553527 : Int) * (-3291553527 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10834324621106139729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G005082P04AtanDown * q11EdgeS005G005082P04AtanDown) = N3.frac (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P04AtanDown ^ 2) = (q11EdgeS005G005082P04AtanDown * q11EdgeS005G005082P04AtanDown) := pow_two q11EdgeS005G005082P04AtanDown
  have hBridge10 : (q11EdgeS005G005082P04AtanDown ^ 2) = N3.frac (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10834324621106139729 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10834324621106139729 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P04AtanP0 * (q11EdgeS005G005082P04AtanDown ^ 2)) = N3.frac (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10834324621106139729 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (10834324621106139729 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P04AtanP0 * (q11EdgeS005G005082P04AtanDown ^ 2)) = q11EdgeS005G005082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P04AtanDown ^ 2) 0 q11EdgeS005G005082P04AtanP0 q11EdgeS005G005082P04AtanP1 q11EdgeS005G005082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9758f0b57e4ecd1a : q11EdgeS005G005082P04AtanP2 = N3.frac (117382589995506698199353201060072193441) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G005082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P04AtanP2_exact : (q11EdgeS005G005082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G005082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G005082P04AtanP2 = N3.frac (117382589995506698199353201060072193441) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_9758f0b57e4ecd1a
  have hBridge2 : q11EdgeS005G005082P04AtanP1 = N3.frac (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c7c10f4cb765c072
  have hBridge3 : q11EdgeS005G005082P04AtanDown = N3.frac (-3291553527) (137438953472) := by simp only [q11EdgeS005G005082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3291553527 : Int) * (-3291553527 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10834324621106139729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G005082P04AtanDown * q11EdgeS005G005082P04AtanDown) = N3.frac (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P04AtanDown ^ 2) = (q11EdgeS005G005082P04AtanDown * q11EdgeS005G005082P04AtanDown) := pow_two q11EdgeS005G005082P04AtanDown
  have hBridge10 : (q11EdgeS005G005082P04AtanDown ^ 2) = N3.frac (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10834324621106139729 : Int) * (10834324621106139729 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (117382589995506698199353201060072193441 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P04AtanP1 * (q11EdgeS005G005082P04AtanDown ^ 2)) = N3.frac (117382589995506698199353201060072193441) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (117382589995506698199353201060072193441 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (117382589995506698199353201060072193441 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P04AtanP1 * (q11EdgeS005G005082P04AtanDown ^ 2)) = q11EdgeS005G005082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P04AtanDown ^ 2) 1 q11EdgeS005G005082P04AtanP1 q11EdgeS005G005082P04AtanP2 q11EdgeS005G005082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a774888b3c8b1c14 : q11EdgeS005G005082P04AtanP3 = N3.frac (1271761084877525455963109944684867602171099586193263317489) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G005082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P04AtanP3_exact : (q11EdgeS005G005082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G005082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G005082P04AtanP3 = N3.frac (1271761084877525455963109944684867602171099586193263317489) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a774888b3c8b1c14
  have hBridge2 : q11EdgeS005G005082P04AtanP2 = N3.frac (117382589995506698199353201060072193441) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_9758f0b57e4ecd1a
  have hBridge3 : q11EdgeS005G005082P04AtanDown = N3.frac (-3291553527) (137438953472) := by simp only [q11EdgeS005G005082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3291553527 : Int) * (-3291553527 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10834324621106139729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G005082P04AtanDown * q11EdgeS005G005082P04AtanDown) = N3.frac (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P04AtanDown ^ 2) = (q11EdgeS005G005082P04AtanDown * q11EdgeS005G005082P04AtanDown) := pow_two q11EdgeS005G005082P04AtanDown
  have hBridge10 : (q11EdgeS005G005082P04AtanDown ^ 2) = N3.frac (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (117382589995506698199353201060072193441 : Int) * (10834324621106139729 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (1271761084877525455963109944684867602171099586193263317489 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P04AtanP2 * (q11EdgeS005G005082P04AtanDown ^ 2)) = N3.frac (1271761084877525455963109944684867602171099586193263317489) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1271761084877525455963109944684867602171099586193263317489 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (1271761084877525455963109944684867602171099586193263317489 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P04AtanP2 * (q11EdgeS005G005082P04AtanDown ^ 2)) = q11EdgeS005G005082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P04AtanDown ^ 2) 2 q11EdgeS005G005082P04AtanP2 q11EdgeS005G005082P04AtanP3 q11EdgeS005G005082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_21e944b0e3598185 : q11EdgeS005G005082P04AtanP4 = N3.frac (13778672434053229193997019891515735071853634139031904746717777706812923420481) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G005082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P04AtanP4_exact : (q11EdgeS005G005082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G005082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G005082P04AtanP4 = N3.frac (13778672434053229193997019891515735071853634139031904746717777706812923420481) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_21e944b0e3598185
  have hBridge2 : q11EdgeS005G005082P04AtanP3 = N3.frac (1271761084877525455963109944684867602171099586193263317489) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a774888b3c8b1c14
  have hBridge3 : q11EdgeS005G005082P04AtanDown = N3.frac (-3291553527) (137438953472) := by simp only [q11EdgeS005G005082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3291553527 : Int) * (-3291553527 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10834324621106139729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G005082P04AtanDown * q11EdgeS005G005082P04AtanDown) = N3.frac (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P04AtanDown ^ 2) = (q11EdgeS005G005082P04AtanDown * q11EdgeS005G005082P04AtanDown) := pow_two q11EdgeS005G005082P04AtanDown
  have hBridge10 : (q11EdgeS005G005082P04AtanDown ^ 2) = N3.frac (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1271761084877525455963109944684867602171099586193263317489 : Int) * (10834324621106139729 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (13778672434053229193997019891515735071853634139031904746717777706812923420481 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P04AtanP3 * (q11EdgeS005G005082P04AtanDown ^ 2)) = N3.frac (13778672434053229193997019891515735071853634139031904746717777706812923420481) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13778672434053229193997019891515735071853634139031904746717777706812923420481 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (13778672434053229193997019891515735071853634139031904746717777706812923420481 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P04AtanP3 * (q11EdgeS005G005082P04AtanDown ^ 2)) = q11EdgeS005G005082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P04AtanDown ^ 2) 3 q11EdgeS005G005082P04AtanP3 q11EdgeS005G005082P04AtanP4 q11EdgeS005G005082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_83f3394f56ae0add : q11EdgeS005G005082P04AtanP5 = N3.frac (149282609998419364439208078129501409615990121980601842957073182639498614220788199108248606389649) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G005082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P04AtanP5_exact : (q11EdgeS005G005082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G005082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G005082P04AtanP5 = N3.frac (149282609998419364439208078129501409615990121980601842957073182639498614220788199108248606389649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_83f3394f56ae0add
  have hBridge2 : q11EdgeS005G005082P04AtanP4 = N3.frac (13778672434053229193997019891515735071853634139031904746717777706812923420481) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_21e944b0e3598185
  have hBridge3 : q11EdgeS005G005082P04AtanDown = N3.frac (-3291553527) (137438953472) := by simp only [q11EdgeS005G005082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3291553527 : Int) * (-3291553527 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10834324621106139729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G005082P04AtanDown * q11EdgeS005G005082P04AtanDown) = N3.frac (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P04AtanDown ^ 2) = (q11EdgeS005G005082P04AtanDown * q11EdgeS005G005082P04AtanDown) := pow_two q11EdgeS005G005082P04AtanDown
  have hBridge10 : (q11EdgeS005G005082P04AtanDown ^ 2) = N3.frac (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13778672434053229193997019891515735071853634139031904746717777706812923420481 : Int) * (10834324621106139729 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (149282609998419364439208078129501409615990121980601842957073182639498614220788199108248606389649 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P04AtanP4 * (q11EdgeS005G005082P04AtanDown ^ 2)) = N3.frac (149282609998419364439208078129501409615990121980601842957073182639498614220788199108248606389649) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (149282609998419364439208078129501409615990121980601842957073182639498614220788199108248606389649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (149282609998419364439208078129501409615990121980601842957073182639498614220788199108248606389649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P04AtanP4 * (q11EdgeS005G005082P04AtanDown ^ 2)) = q11EdgeS005G005082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P04AtanDown ^ 2) 4 q11EdgeS005G005082P04AtanP4 q11EdgeS005G005082P04AtanP5 q11EdgeS005G005082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b770911785541966 : q11EdgeS005G005082P04AtanP6 = N3.frac (1617376257008860506996528860390478531044004040388987017161491451638313909386190203234018126016059628994854013265121) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G005082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P04AtanP6_exact : (q11EdgeS005G005082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G005082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G005082P04AtanP6 = N3.frac (1617376257008860506996528860390478531044004040388987017161491451638313909386190203234018126016059628994854013265121) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_b770911785541966
  have hBridge2 : q11EdgeS005G005082P04AtanP5 = N3.frac (149282609998419364439208078129501409615990121980601842957073182639498614220788199108248606389649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_83f3394f56ae0add
  have hBridge3 : q11EdgeS005G005082P04AtanDown = N3.frac (-3291553527) (137438953472) := by simp only [q11EdgeS005G005082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3291553527 : Int) * (-3291553527 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10834324621106139729 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G005082P04AtanDown * q11EdgeS005G005082P04AtanDown) = N3.frac (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P04AtanDown ^ 2) = (q11EdgeS005G005082P04AtanDown * q11EdgeS005G005082P04AtanDown) := pow_two q11EdgeS005G005082P04AtanDown
  have hBridge10 : (q11EdgeS005G005082P04AtanDown ^ 2) = N3.frac (10834324621106139729) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (149282609998419364439208078129501409615990121980601842957073182639498614220788199108248606389649 : Int) * (10834324621106139729 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (1617376257008860506996528860390478531044004040388987017161491451638313909386190203234018126016059628994854013265121 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P04AtanP5 * (q11EdgeS005G005082P04AtanDown ^ 2)) = N3.frac (1617376257008860506996528860390478531044004040388987017161491451638313909386190203234018126016059628994854013265121) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1617376257008860506996528860390478531044004040388987017161491451638313909386190203234018126016059628994854013265121 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (1617376257008860506996528860390478531044004040388987017161491451638313909386190203234018126016059628994854013265121 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P04AtanP5 * (q11EdgeS005G005082P04AtanDown ^ 2)) = q11EdgeS005G005082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P04AtanDown ^ 2) 5 q11EdgeS005G005082P04AtanP5 q11EdgeS005G005082P04AtanP6 q11EdgeS005G005082P04AtanP5_exact hBridge19
def q11EdgeS005G005082P04AtanSeries : QI := ⟨((-748238528516752418789006767691375060392228253887596633647143991203358170967022571965648636710149428367242720372715926389965198474383719398682875287 : Rat) / (5005 * 2 ^ 481)), ((-748238528488331888979442592382232464765874768371959139820965514833547356436036116180037360324724741079036034743534952625265732268275551690692536937 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS005G005082P04AtanShifted : QI := ⟨((1310362615256617532034738020539339257408122318291026537269787729567268080470728866390505754333365423711346007089428608211660640792222587368617531785362431821374489 : Rat) / (477313995361328125 * 2 ^ 481)), ((262072523051865584994304417124717477600522536354621534576201845683387072052532892894637505837433631257650269642236584686994781772233760180082869390110619522690043 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS005G005082P04AtanPositive : QI := ⟨((1310362615256617532034738020539339257408122318291026537269787729567268080470728866390505754333365423711346007089428608211660640792222587368617531785362431821374489 : Rat) / (477313995361328125 * 2 ^ 481)), ((262072523051865584994304417124717477600522536354621534576201845683387072052532892894637505837433631257650269642236584686994781772233760180082869390110619522690043 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS005G005082P04AtanValue : QI := ⟨((241729270893 : Rat) / 549755813888), ((120864635447 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_70972ef771167972 : q11EdgeS005G005082P04AtanSeries.lo = N3.frac (-748238528516752418789006767691375060392228253887596633647143991203358170967022571965648636710149428367242720372715926389965198474383719398682875287) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G005082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_559588b5f3aa3c2a : q11EdgeS005G005082P04AtanSeries.hi = N3.frac (-748238528488331888979442592382232464765874768371959139820965514833547356436036116180037360324724741079036034743534952625265732268275551690692536937) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G005082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P04AtanSeries_exact : atser q11EdgeS005G005082P04AtanRatio = q11EdgeS005G005082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G005082P04AtanRatio q11EdgeS005G005082P04AtanDown q11EdgeS005G005082P04AtanUp q11EdgeS005G005082P04AtanH0 q11EdgeS005G005082P04AtanP6 q11EdgeS005G005082P04AtanSeries
    q11EdgeS005G005082P04AtanDown_exact q11EdgeS005G005082P04AtanUp_exact q11EdgeS005G005082P04AtanH0_exact q11EdgeS005G005082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P04AtanDown = N3.frac (-3291553527) (137438953472) := by simp only [q11EdgeS005G005082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082P04AtanUp = N3.frac (-26332428215) (1099511627776) := by simp only [q11EdgeS005G005082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G005082P04AtanH0 = N3.frac (925712469664873963391852136946714572105782926609559093301732457381846754467505032647410398437045363535841155034413) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_452cc952d8cf1eff
  have hBridge7 : q11EdgeS005G005082P04AtanP6 = N3.frac (1617376257008860506996528860390478531044004040388987017161491451638313909386190203234018126016059628994854013265121) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_b770911785541966
  have hInt8 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-3291553527 : Int) * 1 < (0 : Int) * 137438953472 := by decide +kernel
  have hBridge11 : q11EdgeS005G005082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-3291553527 : Int) * (925712469664873963391852136946714572105782926609559093301732457381846754467505032647410398437045363535841155034413 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (-3047032144513296402212919784429445360877085609178076385472239545305594870441019197100833844391931953805395144765275916524651 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G005082P04AtanDown * q11EdgeS005G005082P04AtanH0) = N3.frac (-3047032144513296402212919784429445360877085609178076385472239545305594870441019197100833844391931953805395144765275916524651) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G005082P04AtanDown) = N3.frac (3291553527) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-3291553527) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (3291553527 : Int) * (1617376257008860506996528860390478531044004040388987017161491451638313909386190203234018126016059628994854013265121 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (5323680523243573272055432747175570206075670491344620668295116716220442076773272768547779169070091530460323192212913813631767 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G005082P04AtanDown) * q11EdgeS005G005082P04AtanP6) = N3.frac (5323680523243573272055432747175570206075670491344620668295116716220442076773272768547779169070091530460323192212913813631767) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (5323680523243573272055432747175570206075670491344620668295116716220442076773272768547779169070091530460323192212913813631767 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (5323680523243573272055432747175570206075670491344620668295116716220442076773272768547779169070091530460323192212913813631767 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G005082P04AtanDown) * q11EdgeS005G005082P04AtanP6) / (13 : Rat)) = N3.frac (5323680523243573272055432747175570206075670491344620668295116716220442076773272768547779169070091530460323192212913813631767) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-3047032144513296402212919784429445360877085609178076385472239545305594870441019197100833844391931953805395144765275916524651 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (5323680523243573272055432747175570206075670491344620668295116716220442076773272768547779169070091530460323192212913813631767 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-748238528516752418789006767691375060392228253887596633647143991203358170967022571965648636710149428367242720372715926389965198474383719398682875287 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G005082P04AtanDown * q11EdgeS005G005082P04AtanH0) - (((-q11EdgeS005G005082P04AtanDown) * q11EdgeS005G005082P04AtanP6) / (13 : Rat))) = N3.frac (-748238528516752418789006767691375060392228253887596633647143991203358170967022571965648636710149428367242720372715926389965198474383719398682875287) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-3047032144513296402212919784429445360877085609178076385472239545305594870441019197100833844391931953805395144765275916524651 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (5323680523243573272055432747175570206075670491344620668295116716220442076773272768547779169070091530460323192212913813631767 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-748238528516752418784907533688477508972745570672271444588465724925022813052435332094158896311034008335460930412531955911510749616379775762186414697 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G005082P04AtanDown * q11EdgeS005G005082P04AtanH0) + (((-q11EdgeS005G005082P04AtanDown) * q11EdgeS005G005082P04AtanP6) / (13 : Rat))) = N3.frac (-748238528516752418784907533688477508972745570672271444588465724925022813052435332094158896311034008335460930412531955911510749616379775762186414697) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-26332428215 : Int) * 137438953472 - (-3291553527 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge44 : (q11EdgeS005G005082P04AtanUp - q11EdgeS005G005082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-748238528516752418784907533688477508972745570672271444588465724925022813052435332094158896311034008335460930412531955911510749616379775762186414697 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-748238528488331888979442592382232464765874768371959139820965514833547356436036116180037360324724741079036034743534952625265732268275551690692536937 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G005082P04AtanDown * q11EdgeS005G005082P04AtanH0) + (((-q11EdgeS005G005082P04AtanDown) * q11EdgeS005G005082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G005082P04AtanUp - q11EdgeS005G005082P04AtanDown)) = N3.frac (-748238528488331888979442592382232464765874768371959139820965514833547356436036116180037360324724741079036034743534952625265732268275551690692536937) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G005082P04AtanSeries.lo = N3.frac (-748238528516752418789006767691375060392228253887596633647143991203358170967022571965648636710149428367242720372715926389965198474383719398682875287) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_70972ef771167972
  have hBridge53 : q11EdgeS005G005082P04AtanSeries.hi = N3.frac (-748238528488331888979442592382232464765874768371959139820965514833547356436036116180037360324724741079036034743534952625265732268275551690692536937) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_559588b5f3aa3c2a
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-748238528516752418789006767691375060392228253887596633647143991203358170967022571965648636710149428367242720372715926389965198474383719398682875287 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (-748238528516752418789006767691375060392228253887596633647143991203358170967022571965648636710149428367242720372715926389965198474383719398682875287 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G005082P04AtanDown * q11EdgeS005G005082P04AtanH0) - (((-q11EdgeS005G005082P04AtanDown) * q11EdgeS005G005082P04AtanP6) / (13 : Rat))) = q11EdgeS005G005082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-748238528488331888979442592382232464765874768371959139820965514833547356436036116180037360324724741079036034743534952625265732268275551690692536937 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (-748238528488331888979442592382232464765874768371959139820965514833547356436036116180037360324724741079036034743534952625265732268275551690692536937 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G005082P04AtanDown * q11EdgeS005G005082P04AtanH0) + (((-q11EdgeS005G005082P04AtanDown) * q11EdgeS005G005082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G005082P04AtanUp - q11EdgeS005G005082P04AtanDown)) = q11EdgeS005G005082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f86555aef2dfd954 : q11EdgeS005G005082P04AtanShifted.lo = N3.frac (1310362615256617532034738020539339257408122318291026537269787729567268080470728866390505754333365423711346007089428608211660640792222587368617531785362431821374489) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G005082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_21938959ec34c744 : q11EdgeS005G005082P04AtanShifted.hi = N3.frac (262072523051865584994304417124717477600522536354621534576201845683387072052532892894637505837433631257650269642236584686994781772233760180082869390110619522690043) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G005082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P04AtanShifted_exact : atanS q11EdgeS005G005082P04AtanReduced = q11EdgeS005G005082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G005082P04AtanReduced q11EdgeS005G005082P04AtanRatio q11EdgeS005G005082P04AtanIndex q11EdgeS005G005082P04AtanSeries q11EdgeS005G005082P04AtanShifted
    q11EdgeS005G005082P04AtanIndex_exact q11EdgeS005G005082P04AtanRatio_exact q11EdgeS005G005082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G005082P04AtanSeries.lo = N3.frac (-748238528516752418789006767691375060392228253887596633647143991203358170967022571965648636710149428367242720372715926389965198474383719398682875287) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_70972ef771167972
  have hBridge9 : q11EdgeS005G005082P04AtanSeries.hi = N3.frac (-748238528488331888979442592382232464765874768371959139820965514833547356436036116180037360324724741079036034743534952625265732268275551690692536937) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_559588b5f3aa3c2a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (-748238528516752418789006767691375060392228253887596633647143991203358170967022571965648636710149428367242720372715926389965198474383719398682875287 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (1310362615256617532034738020539339257408122318291026537269787729567268080470728866390505754333365423711346007089428608211660640792222587368617531785362431821374489 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G005082P04AtanSeries.lo) = N3.frac (1310362615256617532034738020539339257408122318291026537269787729567268080470728866390505754333365423711346007089428608211660640792222587368617531785362431821374489) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (-748238528488331888979442592382232464765874768371959139820965514833547356436036116180037360324724741079036034743534952625265732268275551690692536937 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (262072523051865584994304417124717477600522536354621534576201845683387072052532892894637505837433631257650269642236584686994781772233760180082869390110619522690043 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G005082P04AtanSeries.hi) = N3.frac (262072523051865584994304417124717477600522536354621534576201845683387072052532892894637505837433631257650269642236584686994781772233760180082869390110619522690043) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G005082P04AtanShifted.lo = N3.frac (1310362615256617532034738020539339257408122318291026537269787729567268080470728866390505754333365423711346007089428608211660640792222587368617531785362431821374489) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f86555aef2dfd954
  have hBridge21 : q11EdgeS005G005082P04AtanShifted.hi = N3.frac (262072523051865584994304417124717477600522536354621534576201845683387072052532892894637505837433631257650269642236584686994781772233760180082869390110619522690043) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_21938959ec34c744
  have hInt22 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1310362615256617532034738020539339257408122318291026537269787729567268080470728866390505754333365423711346007089428608211660640792222587368617531785362431821374489 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (1310362615256617532034738020539339257408122318291026537269787729567268080470728866390505754333365423711346007089428608211660640792222587368617531785362431821374489 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G005082P04AtanSeries.lo) = q11EdgeS005G005082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (262072523051865584994304417124717477600522536354621534576201845683387072052532892894637505837433631257650269642236584686994781772233760180082869390110619522690043 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (262072523051865584994304417124717477600522536354621534576201845683387072052532892894637505837433631257650269642236584686994781772233760180082869390110619522690043 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G005082P04AtanSeries.hi) = q11EdgeS005G005082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G005082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d497b5fb72a05378 : q11EdgeS005G005082P04AtanPositive.lo = N3.frac (1310362615256617532034738020539339257408122318291026537269787729567268080470728866390505754333365423711346007089428608211660640792222587368617531785362431821374489) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G005082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b0f2ec7dd58ab1e5 : q11EdgeS005G005082P04AtanPositive.hi = N3.frac (262072523051865584994304417124717477600522536354621534576201845683387072052532892894637505837433631257650269642236584686994781772233760180082869390110619522690043) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G005082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P04AtanPositive_exact : atanP q11EdgeS005G005082P04AtanMagnitude = q11EdgeS005G005082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G005082P04AtanMagnitude q11EdgeS005G005082P04AtanReduced q11EdgeS005G005082P04AtanShifted q11EdgeS005G005082P04AtanPositive
    q11EdgeS005G005082P04AtanReduced_exact q11EdgeS005G005082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P04AtanMagnitude = N3.frac (190510506758539326851) (404981560470000000000) := by simp only [q11EdgeS005G005082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (190510506758539326851 : Int) * 1 ≤ (1 : Int) * 404981560470000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G005082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082P04AtanShifted.lo = N3.frac (1310362615256617532034738020539339257408122318291026537269787729567268080470728866390505754333365423711346007089428608211660640792222587368617531785362431821374489) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f86555aef2dfd954
  have hBridge10 : q11EdgeS005G005082P04AtanShifted.hi = N3.frac (262072523051865584994304417124717477600522536354621534576201845683387072052532892894637505837433631257650269642236584686994781772233760180082869390110619522690043) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_21938959ec34c744
  have hBridge11 : q11EdgeS005G005082P04AtanPositive.lo = N3.frac (1310362615256617532034738020539339257408122318291026537269787729567268080470728866390505754333365423711346007089428608211660640792222587368617531785362431821374489) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d497b5fb72a05378
  have hBridge12 : q11EdgeS005G005082P04AtanPositive.hi = N3.frac (262072523051865584994304417124717477600522536354621534576201845683387072052532892894637505837433631257650269642236584686994781772233760180082869390110619522690043) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b0f2ec7dd58ab1e5
  have hInt13 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (1310362615256617532034738020539339257408122318291026537269787729567268080470728866390505754333365423711346007089428608211660640792222587368617531785362431821374489 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (1310362615256617532034738020539339257408122318291026537269787729567268080470728866390505754333365423711346007089428608211660640792222587368617531785362431821374489 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G005082P04AtanShifted.lo = q11EdgeS005G005082P04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt19 : (262072523051865584994304417124717477600522536354621534576201845683387072052532892894637505837433631257650269642236584686994781772233760180082869390110619522690043 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (262072523051865584994304417124717477600522536354621534576201845683387072052532892894637505837433631257650269642236584686994781772233760180082869390110619522690043 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G005082P04AtanShifted.hi = q11EdgeS005G005082P04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G005082P04AtanValue_exact : atanI q11EdgeS005G005082P04AtanArgument = q11EdgeS005G005082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G005082P04AtanArgument q11EdgeS005G005082P04AtanMagnitude q11EdgeS005G005082P04AtanPositive q11EdgeS005G005082P04AtanValue
    q11EdgeS005G005082P04AtanMagnitude_exact q11EdgeS005G005082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P04AtanArgument = N3.frac (190510506758539326851) (404981560470000000000) := by simp only [q11EdgeS005G005082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 404981560470000000000 ≤ (190510506758539326851 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G005082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082P04AtanPositive.lo = N3.frac (1310362615256617532034738020539339257408122318291026537269787729567268080470728866390505754333365423711346007089428608211660640792222587368617531785362431821374489) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d497b5fb72a05378
  have hBridge10 : q11EdgeS005G005082P04AtanPositive.hi = N3.frac (262072523051865584994304417124717477600522536354621534576201845683387072052532892894637505837433631257650269642236584686994781772233760180082869390110619522690043) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b0f2ec7dd58ab1e5
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (483458541786 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) ≤ (1310362615256617532034738020539339257408122318291026537269787729567268080470728866390505754333365423711346007089428608211660640792222587368617531785362431821374489 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1845396771466632894372067100685643541889374032356542588062945520049153630358262067945047387013683014656944685057233087839701853821352356996130862037284870070206464 rfl
  have hInt13 : (1310362615256617532034738020539339257408122318291026537269787729567268080470728866390505754333365423711346007089428608211660640792222587368617531785362431821374489 : Int) * 1099511627776 < ((483458541786 : Int)+1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1134711774662887735141653246740732297395853496032087441624951319650588792278328303892975235253616125444475486730532443240871632177724079610845137962715129929793535 rfl
  have hBridge14 : (rdn q11EdgeS005G005082P04AtanPositive.lo) = N3.frac (483458541786) 1099511627776 := root129_rdn_cert (483458541786 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((483458541788 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (262072523051865584994304417124717477600522536354621534576201845683387072052532892894637505837433631257650269642236584686994781772233760180082869390110619522690043 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 369079355034626546451667080058478766386616665592932690051846200077310250674242920204082336795279719200832289841371175044884761031974019352109228096733345237434367 rfl
  have hInt17 : (262072523051865584994304417124717477600522536354621534576201845683387072052532892894637505837433631257650269642236584686994781772233760180082869390110619522690043 : Int) * 1099511627776 ≤ (483458541788 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 226942354191277579451076989426796401470428840084793315885733167862638233853075154163522187658180108819451744516181931171229936167841267969285971903266654762565632 rfl
  have hBridge18 : (rup q11EdgeS005G005082P04AtanPositive.hi) = N3.frac (483458541788) 1099511627776 := root129_rup_cert (483458541788 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G005082P04AtanValue.lo = N3.frac (241729270893) (549755813888) := by simp only [q11EdgeS005G005082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G005082P04AtanValue.hi = N3.frac (120864635447) (274877906944) := by simp only [q11EdgeS005G005082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (483458541786 : Int) * 549755813888 = (241729270893 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G005082P04AtanPositive.lo) = q11EdgeS005G005082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (483458541788 : Int) * 274877906944 = (120864635447 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G005082P04AtanPositive.hi) = q11EdgeS005G005082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G005082P04 : EV := ⟨⟨((23881011281 : Rat) / 274877906944), ((95524045129 : Rat) / 1099511627776)⟩, ⟨((250480571011 : Rat) / 1099511627776), ((125240285507 : Rat) / 549755813888)⟩, ⟨((241729270893 : Rat) / 549755813888), ((120864635447 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G005082P04AtU_exact : edge q11EdgeS005G005082P04U q11EdgeS005G005082Y = q11EdgeS005G005082P04 := by
  refine q11Edge082_exact q11EdgeS005G005082P04U q11EdgeS005G005082Y q11EdgeS005G005082P04LogArgument q11EdgeS005G005082P04AtanArgument q11EdgeS005G005082P04LogValue q11EdgeS005G005082P04AtanValue q11EdgeS005G005082P04
    q11EdgeS005G005082P04LogArgument_exact q11EdgeS005G005082P04AtanArgument_exact q11EdgeS005G005082P04LogValue_exact q11EdgeS005G005082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P04U = N3.frac (190510506758539326851) (356375797868763245000) := by simp only [q11EdgeS005G005082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 356375797868763245000 ≤ (190510506758539326851 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G005082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (71275159573752649 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 71275159573752649 ≤ (80996312094000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G005082P04LogValue.lo = N3.frac (250480571011) (549755813888) := by simp only [q11EdgeS005G005082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G005082P04LogValue.hi = N3.frac (125240285507) (274877906944) := by simp only [q11EdgeS005G005082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (250480571011 : Int) * (1099511627776 : Int) = (250480571011 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P04LogValue.lo) = N3.frac (250480571011) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (125240285507 : Int) * (549755813888 : Int) = (125240285507 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P04LogValue.hi) = N3.frac (125240285507) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G005082P04AtanValue.lo = N3.frac (241729270893) (549755813888) := by simp only [q11EdgeS005G005082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G005082P04AtanValue.hi = N3.frac (120864635447) (274877906944) := by simp only [q11EdgeS005G005082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((250480571011 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-849031056765 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P04LogValue.lo) - (1 : Rat)) = N3.frac (-849031056765) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (78367866722930925426781978624000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (190510506758539326851 : Int) * (-849031056765 : Int) * (78367866722930925426781978624000 : Int) = (-32349867375607663872823253939403 : Int) * 356375797868763245000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P04LogValue.lo) - (1 : Rat))) = N3.frac (-32349867375607663872823253939403) (78367866722930925426781978624000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (306124479386448927448367104 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (80996312094000000 : Int) * (241729270893 : Int) * (306124479386448927448367104 : Int) = (152962339589878891249546875 : Int) * 71275159573752649 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G005082Y * q11EdgeS005G005082P04AtanValue.lo) = N3.frac (152962339589878891249546875) (306124479386448927448367104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (78367866722930925426781978624000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (306124479386448927448367104 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (78367866722930925426781978624000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-32349867375607663872823253939403 : Int) * 306124479386448927448367104 + (152962339589878891249546875 : Int) * 78367866722930925426781978624000) * (78367866722930925426781978624000 : Int) = (6808491559401332287060746060597 : Int) * 78367866722930925426781978624000 * 306124479386448927448367104 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P04AtanValue.lo)) = N3.frac (6808491559401332287060746060597) (78367866722930925426781978624000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((125240285507 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-424515528381 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P04LogValue.hi) - (1 : Rat)) = N3.frac (-424515528381) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (195919666807327313566954946560000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (190510506758539326851 : Int) * (-424515528381 : Int) * (195919666807327313566954946560000 : Int) = (-80874668438733393921920325858231 : Int) * 356375797868763245000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P04LogValue.hi) - (1 : Rat))) = N3.frac (-80874668438733393921920325858231) (195919666807327313566954946560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (153062239693224463724183552 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (80996312094000000 : Int) * (120864635447 : Int) * (153062239693224463724183552 : Int) = (76481169795255837468890625 : Int) * 71275159573752649 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G005082Y * q11EdgeS005G005082P04AtanValue.hi) = N3.frac (76481169795255837468890625) (153062239693224463724183552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (195919666807327313566954946560000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (153062239693224463724183552 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (195919666807327313566954946560000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-80874668438733393921920325858231 : Int) * 153062239693224463724183552 + (76481169795255837468890625 : Int) * 195919666807327313566954946560000) * (195919666807327313566954946560000 : Int) = (17021228899194078038259674141769 : Int) * 195919666807327313566954946560000 * 153062239693224463724183552 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P04AtanValue.hi)) = N3.frac (17021228899194078038259674141769) (195919666807327313566954946560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (78367866722930925426781978624000 : Nat) := by decide +kernel
  have hInt79 : (95524045124 : Int) * 78367866722930925426781978624000 ≤ (6808491559401332287060746060597 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (6808491559401332287060746060597 : Int) * 1099511627776 < ((95524045124 : Int)+1) * 78367866722930925426781978624000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P04AtanValue.lo))) = N3.frac (95524045124) 1099511627776 := root129_rdn_cert (95524045124 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (195919666807327313566954946560000 : Nat) := by decide +kernel
  have hInt83 : ((95524045129 : Int)-1) * 195919666807327313566954946560000 < (17021228899194078038259674141769 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (17021228899194078038259674141769 : Int) * 1099511627776 ≤ (95524045129 : Int) * 195919666807327313566954946560000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P04AtanValue.hi))) = N3.frac (95524045129) 1099511627776 := root129_rup_cert (95524045129 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G005082P04.g.lo = N3.frac (23881011281) (274877906944) := by simp only [q11EdgeS005G005082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (95524045124 : Int) * 274877906944 = (23881011281 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P04AtanValue.lo))) = q11EdgeS005G005082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G005082P04.g.hi = N3.frac (95524045129) (1099511627776) := by simp only [q11EdgeS005G005082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (95524045129 : Int) * 1099511627776 = (95524045129 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P04AtanValue.hi))) = q11EdgeS005G005082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G005082P04.l.lo = N3.frac (250480571011) (1099511627776) := by simp only [q11EdgeS005G005082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (250480571011 : Int) * 1099511627776 = (250480571011 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P04LogValue.lo) = q11EdgeS005G005082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G005082P04.l.hi = N3.frac (125240285507) (549755813888) := by simp only [q11EdgeS005G005082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (125240285507 : Int) * 549755813888 = (125240285507 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P04LogValue.hi) = q11EdgeS005G005082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G005082P04.a.lo = N3.frac (241729270893) (549755813888) := by simp only [q11EdgeS005G005082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (241729270893 : Int) * 549755813888 = (241729270893 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G005082P04AtanValue.lo = q11EdgeS005G005082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G005082P04.a.hi = N3.frac (120864635447) (274877906944) := by simp only [q11EdgeS005G005082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (120864635447 : Int) * 274877906944 = (120864635447 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G005082P04AtanValue.hi = q11EdgeS005G005082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G005082P04_exact : edge (q11EdgeS005G005082X - pinnedEdge 4) q11EdgeS005G005082Y = q11EdgeS005G005082P04 := by
  rw [q11EdgeS005G005082P04U_exact]
  exact q11EdgeS005G005082P04AtU_exact

end Li2Lean.P0.Q11Data
end
